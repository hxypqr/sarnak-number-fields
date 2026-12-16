module

public import SarnakK.TowerTable
public import SarnakK.TowerCover
public import SarnakK.TowerAccuracy
public import SarnakK.RaisingBridgeRegionRaise

/-!
# A lift on moving cells with a single controlled threshold
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}


set_option maxHeartbeats 3000000 in
theorem CutModel.region_raise_rate (model : CutModel e S) (A : BallSupply K)
    {L b : ℝ} (hL : 1 < L) (hb : 0 < b) :
    ∃ C₀ R : ℝ, 1 ≤ C₀ ∧ 0 < R ∧ ∀ {a H G ε c : ℕ → ℝ} {B : ℝ},
    (∀ n, 0 < a n) → (∀ n, C₀*a n ≤ H n) → (∀ n, H n*R ≤ G n) →
    (∀ n, 0 < ε n) → (∀ n, 0 < c n) → 0 ≤ B →
    RealTowerBound a → RealTowerBound H → RealTowerBound (fun n => (ε n)⁻¹) →
    RealTowerBound (fun n => (c n)⁻¹) →
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ RealTowerBound (fun n => (t n)⁻¹) ∧
    ∀ k : ℕ → ℕ, TowerBound k → TowerEventually (fun n i =>
      ∀ {P J I : Finset (𝓞 K)} {h : ℕ} {Y ξ : ℝ},
      (∃ m : ℕ, h = 2^m) → ((i:ℝ)+1)^7 ≤ h → Real.log h ≤ B*((i:ℝ)+1) →
      gridRadius K i ≤ Y → A.Cell i ξ (c n) P → Filled J L Y b → Filled I L Y b →
      (∀ p ∈ P, ∀ x, onMesh e J h x → onMesh e I (2^i*h) (p*x)) →
      CutApproximation e S (k n+2*dK) (k n+2*dK) P (2^i*h) (t n) →
      ∀ X : 𝓞 K → ℂ, WaveCost (regionCut e S (k n) J h) (a n) X →
      ∃ X' : 𝓞 K → ℂ, WaveCost (regionCut e S (k n+2*dK) I (2^i*h)) (H n) X' ∧
        Nonempty (RoundedLift P X X' (ε n) (G n))) := by
  obtain ⟨C,E,ρ,M,D,Z,R,hE,hρ,hM,hD,hZ,hR,hframe⟩ := region_frames e hL hb
  let u := ((tiles e (M+1)).card : ℝ)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  refine ⟨1+u,R,le_add_of_nonneg_right hu,hR,?_⟩
  intro a H G ε c B ha hH hG he hc hB ha' hH' he' hc'
  have haH (n) : a n ≤ H n := (le_mul_of_one_le_left (ha n).le
    (le_add_of_nonneg_right hu)).trans (hH n)
  have hpieces (n) : u*a n ≤ H n :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (ha n).le).trans (hH n)
  have hH₀ (n) := (ha n).trans_le (haH n)
  obtain ⟨η,t,hη,hη',ht,hηb,htb,hr,ht'⟩ := accuracy_rate ha hH₀ hR he ha' hH' he'
  let V (n) := 2/(c n*(3/4))
  have hV (n) : 0 ≤ V n := by have := hc n; unfold V; positivity
  have hV' : RealTowerBound V := (RealTowerBound.const 2).div
    (hc'.inv_product (.const ((3:ℝ)/4)⁻¹) (fun _ => by norm_num))
    (fun n => by have := hc n; positivity)
  refine ⟨t,ht,htb,?_⟩
  intro k hk
  obtain ⟨r,hr',hcover⟩ := model.cover_rate hk hη hηb
  have hparam := table_parameters_rate e hr' M (S := C) hR.le hB hD.le (div_pos hZ hρ)
    hV hE.le (fun n => (hH₀ n).le) he hη hV' hH' he' hηb
  have hfix := (all_cell_bands A).and (hframe.and (gridRadius_power K (2*dK+1)))
  apply ((hcover.and hparam).and (TowerEventually.of_fixed hfix)).mono
  rintro n i ⟨⟨hcov,hpar⟩,hband,hf,hy⟩ P J I h Y ξ hpow hh hlog hY hcell hj hI hp hapx X hX
  have hh' : 0 < h := by obtain ⟨m,rfl⟩ := hpow; positivity
  have him : (i:ℝ)+1 ≤ h := (le_self_pow₀
    (le_add_of_nonneg_left (Nat.cast_nonneg i)) (by decide : 7 ≠ 0)).trans hh
  have hmh : i ≤ h := Nat.cast_le.mp ((le_add_of_nonneg_right zero_le_one).trans him)
  obtain ⟨T,hT,hcard,⟨net⟩⟩ := hcov h hmh
  let _ : Nonempty T := ⟨(net.cover 0 (Or.inl rfl)).choose⟩
  have band := hband (hc n) hcell hpow hY
  have F := hf hh' hY band hj hI
  obtain ⟨m,θ,B₀,hm,hθ,hlen,hB₀,hB₀',hsamp⟩ := hpar hh' hh hlog hcard band.ne
    band.prime band.narrow band.size (hy.trans hY) F.hi.toGrid.scale F.hi.scale_upper
  obtain ⟨iP⟩ := primeAlphabetFintype band.prime
  exact F.lo.lift F.hi model band.ne band.prime band.comparable band.narrow F.sites F.preimage
    F.bound hM.le hZ hθ F.diameter
    (fun d j v => hp d.val d.property _ ⟨j,v,rfl⟩) F.counts F.density net (ha n) (haH n)
    hB₀ hB₀' hm (hη n) (hη' n) hlen (hr n) (hpieces n) hapx (ht' n) (ht n).le hsamp
    (hG n) hR hX

end SarnakK.PrimeTransfer
