module

public import SarnakK.HeckeBridgeVariation
public import SarnakK.AnnulusMoment
public import SarnakK.RaisingBridgeGrid

/-!
# A concrete harmonic grid for every large annulus-to-side ratio

Take the index set from the doubled annulus at radius Y, and multiply
its indices by the integer side h. The sampling weights are independent
of h. Both normalizing bounds and the embedding in a translated cube
are uniform in the requested relative precision.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

abbrev GridSet (K : Type) [Field K] [NumberField K] (L Y : ℝ) :=
  ↥(annulus K (2*L) Y)

def gridWeight {L Y : ℝ} (y : GridSet K L Y) : ℝ := (OrdinaryLaw.mass y.val)⁻¹

def gridScale (K : Type) [Field K] [NumberField K] (L Y : ℝ) : ℝ :=
  ∑ y : GridSet K L Y, gridWeight y

def gridProb {L Y : ℝ} (y : GridSet K L Y) : ℝ := gridWeight y / gridScale K L Y

theorem gridWeight_bounds {L Y : ℝ} (hL : 0 < L) (hY : 0 < Y) (y : GridSet K L Y) :
    ((2*L)*Y)⁻¹ ^ dK ≤ gridWeight y ∧ gridWeight y ≤ (2*L)^dK / Y^dK := by
  obtain ⟨ha,hb⟩ := annular_mass (by positivity) hY y.property
  unfold gridWeight
  rw [inv_pow]
  have hm : 0 < OrdinaryLaw.mass y.val := lt_of_lt_of_le (by positivity) ha
  refine ⟨(inv_anti₀ hm hb),?_⟩
  have h' := inv_anti₀ (by positivity) ha
  rw [div_pow,inv_div] at h'
  exact h'

theorem gridScale_bounds (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ Y : ℝ in atTop,
      a ≤ gridScale K L Y ∧ gridScale K L Y ≤ b := by
  have hl := zero_lt_one.trans hL
  obtain ⟨c,hc,h⟩ := thick_annulus e hL
  obtain ⟨B,hB,hu⟩ := annulus_harmonic_bound e (show 1 < 2*L by linarith)
  refine ⟨c/(2*L)^dK,B^2,by positivity,by positivity,?_⟩
  filter_upwards [h,hu,eventually_gt_atTop (0 : ℝ)] with Y hc' hu' hY
  constructor
  · calc
      c/(2*L)^dK = c*Y^dK * (((2*L)*Y)⁻¹ ^ dK) := by
        rw [inv_pow,mul_pow (2*L) Y]
        field_simp
      _ ≤ (annulus K (2*L) Y).card * (((2*L)*Y)⁻¹ ^ dK) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = ∑ _y : GridSet K L Y, ((2*L)*Y)⁻¹ ^ dK := by simp [GridSet]
      _ ≤ _ := Finset.sum_le_sum fun y _ => (gridWeight_bounds hl hY y).1
  · refine le_trans (le_of_eq ?_) hu'
    unfold gridScale harmonicMoment gridWeight OrdinaryLaw.mass
    rw [← Finset.sum_coe_sort (annulus K (2*L) Y)]
    simp [normN]

structure AnnulusGrid (e : Coordinates K) (L Y : ℝ) (h : ℕ) (C δ : ℝ) : Prop where
  side : 0 < h
  large : 0 < Y
  scale_pos : 0 < gridScale K L Y
  scale_lower : C⁻¹ ≤ gridScale K L Y
  scale_upper : gridScale K L Y ≤ C
  prob_pos : ∀ y : GridSet K L Y, 0 < gridProb y
  prob_le : ∀ y : GridSet K L Y, gridProb y ≤ C / Y^dK
  prob_sum : ∑ y : GridSet K L Y, gridProb y = 1
  box : ∃ (z : 𝓞 K) (N : ℕ), Y ≤ (N : ℝ) ∧ (N : ℝ) ≤ C * Y ∧
    annulus K (2*L) Y ⊆ (cube e N).image (fun i => z + i)
  cover : ∀ n ∈ annulus K L (h*Y), ∃ y : GridSet K L Y, ∃ v : ↥(cube e h),
    (h : 𝓞 K)*y.val + v.val = n
  error : 0 ≤ δ
  variation : ∀ y : GridSet K L Y, ∀ v : ↥(cube e h),
    |(OrdinaryLaw.mass ((h : 𝓞 K)*y.val+v.val))⁻¹ - (OrdinaryLaw.mass ((h : 𝓞 K)*y.val))⁻¹| ≤
      δ * (OrdinaryLaw.mass ((h : 𝓞 K)*y.val))⁻¹

theorem annulus_grid (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℝ in atTop,
      ∀ h : ℕ, 0 < h → AnnulusGrid e L Y h C δ := by
  have hl := zero_lt_one.trans hL
  obtain ⟨a,b,ha,hb,hscale⟩ := gridScale_bounds e hL
  obtain ⟨D,hD,hbox⟩ := outer_mark_box e (show 1 < 2*L by linarith)
  let C := a⁻¹ + b + D + (2*L)^dK/a
  have hp : 0 < (2*L)^dK/a := by positivity
  have hi : 0 < a⁻¹ := by positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro δ hδ
  filter_upwards [hscale,hbox,grid_covers e hL,grid_variation e hL hδ,
    eventually_gt_atTop (0 : ℝ)] with Y hs hbox' hc hv hY
  intro h hh
  have hs' := ha.trans_le hs.1
  refine ⟨hh,hY,hs',?_,hs.2.trans (by unfold C; linarith),?_,?_,?_,?_,hc h hh,hδ.le,
    fun y v => hv h hh y.val y.property v.val v.property⟩
  · refine le_trans ?_ hs.1
    exact inv_le_of_inv_le₀ ha (by unfold C; linarith)
  · intro y
    exact div_pos (lt_of_lt_of_le (by positivity) (gridWeight_bounds hl hY y).1) hs'
  · intro y
    refine (div_le_div_of_nonneg_right (gridWeight_bounds hl hY y).2 hs'.le).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) ha hs.1).trans ?_
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (by unfold C; linarith) (by positivity)
  · unfold gridProb
    rw [← Finset.sum_div]
    exact div_self hs'.ne'
  · obtain ⟨z,N,hN,hN',hs⟩ := hbox'
    exact ⟨z,N,hN,hN'.trans (mul_le_mul_of_nonneg_right (by unfold C;linarith) hY.le),hs⟩

variable {e : Coordinates K} {L Y C δ : ℝ} {h : ℕ}

theorem AnnulusGrid.weight (G : AnnulusGrid e L Y h C δ) (y : GridSet K L Y) :
    gridScale K L Y * gridProb y / (Fintype.card ↥(cube e h) : ℝ) =
      (OrdinaryLaw.mass ((h : 𝓞 K)*y.val))⁻¹ := by
  rw [gridProb,mul_div_cancel₀ _ G.scale_pos.ne',Fintype.card_coe,card_cube,
    Nat.cast_pow,gridWeight,OrdinaryLaw.mass_mul]
  have hm : OrdinaryLaw.mass (h : 𝓞 K) = (h : ℝ)^dK := by
    rw [OrdinaryLaw.mass,Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank,Nat.cast_pow]
  rw [hm,mul_inv_rev,div_eq_mul_inv]

def AnnulusGrid.toGrid (G : AnnulusGrid e L Y h C δ) :
    HarmonicGrid K ↥(cube e h) (fun y : GridSet K L Y => gridProb y) (gridScale K L Y) δ where
  site y v := (h : 𝓞 K)*y.val + v.val
  inj := cube_tiling_inj e G.side _
  scale := G.scale_pos.le
  error := G.error
  variation := fun y v => by rw [G.weight]; exact G.variation y v

theorem AnnulusGrid.covers (G : AnnulusGrid e L Y h C δ)
    {F : 𝓞 K → ℂ} (hF : ∀ n ∉ annulus K L (h*Y), F n = 0) : G.toGrid.covers F :=
  fun n hn => G.cover n (Classical.byContradiction fun h' => hn (hF n h'))

end SarnakK.PrimeTransfer
