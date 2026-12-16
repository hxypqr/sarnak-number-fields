module

public import SarnakK.RowSignCounts

/-!
# Normalized quantitative linear-forms estimates in every CRT class
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "dK" => Module.finrank ℚ K

/-- The ratio of the main volume to the actual number of cubes. -/
def volumeRatio (e : Coordinates K) (m : ℕ) (R : ℝ) : ℝ :=
  volume.real (cubeBody dK m) * (⌊R⌋₊:ℝ)^(dK*(m+1)) /
    ((cubesIn (centredBox e R) m).card:ℝ)

private theorem volume_comparison (e : Coordinates K) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      0 < (cubesIn (centredBox e R) m).card ∧
      (classScale R:ℝ)^(dK*(m+1)) ≤ C * (cubesIn (centredBox e R) m).card ∧
      |volumeRatio e m R| ≤ 2 := by
  let k := dK*(m+1)
  let V := volume.real (cubeBody dK m)
  have hV : 0 < V := cubeBody_volume_pos dK m
  refine ⟨(3:ℝ)^k/(V/2),by positivity,?_⟩
  filter_upwards [(tendsto_order.mp (centred_count e m)).1 (V/2) (half_lt_self hV),
    tendsto_nat_floor_atTop.eventually (eventually_gt_atTop 0)] with R hR hr
  let L := ((cubesIn (centredBox e R) m).card:ℝ)
  let r := (⌊R⌋₊:ℝ)
  have hpos : 0 < r := Nat.cast_pos.mpr hr
  have h : V/2 * r^k < L := (lt_div_iff₀ (by positivity)).mp hR
  have hL : 0 < L := lt_trans (by positivity) h
  refine ⟨Nat.cast_pos.mp hL,?_,?_⟩
  · rw [classScale,Nat.cast_mul,Nat.cast_ofNat,mul_pow,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : 0 < V/2)]
    simpa only [k,r,L,mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left h.le (show 0 ≤ (3:ℝ)^k by positivity)
  change |V*r^k/L| ≤ 2
  rw [abs_of_pos (by positivity : 0 < V*r^k/L),div_le_iff₀ hL]
  linarith only [h]

local instance countingRing {w : ℕ} (p : Small w) : Fintype (ModRing K p.val) :=
  @Fintype.ofFinite _ (modRing_finite K (small_prime p).pos)

def classMain (K : Type) [Field K] [NumberField K] {m w : ℕ}
    (S : Finset (Finset (Fin m))) (a : Residues K w m) : ℝ :=
  (dedekindZeta_residue K)⁻¹ ^ S.card * factor K S a *
    eulerTail K S w / (Fintype.card (Residues K w m) : ℝ)

theorem QuantitativeKai.classes {e : Coordinates K} (h : QuantitativeKai e)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, ∀ R : ℝ, 2^i ≤ R →
    ∀ w : ℕ, 2 ≤ w → classModulus w ≤ i →
      |volumeRatio e m R| ≤ 2 ∧
      ∀ (S : Finset (Finset (Fin m))) (a : Residues K w m),
      |primeClassMoment K (centredBox e R) S a -
        volumeRatio e m R * classMain K S a| ≤ (i:ℝ)⁻¹ * C := by
  obtain ⟨C,hC,hcomp⟩ := volume_comparison e m
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp hcomp
  refine ⟨C,hC,?_⟩
  filter_upwards [h m hm,kai_empty_rate e m,
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
      (eventually_ge_atTop r₀)] with i h' h₀ hi
  intro R hR w hw hq
  obtain ⟨hcard,hsize,hvol⟩ := hr₀ R (hi.trans hR)
  refine ⟨hvol,?_⟩
  intro S a
  obtain ⟨b,rfl,hb⟩ := bounded_lift e a
  have hr : (2:ℝ)^i ≤ (⌊R⌋₊:ℝ) := dyadic_floor_le hR
  have hq' : (classModulus w:ℝ) ≤ (2:ℝ)^i := by
    exact_mod_cast hq.trans Nat.lt_two_pow_self.le
  have ht := (h' R hR w hw hq b (hb.trans (hq'.trans hr))).count hm hR (h₀ R hR w hq b) S
  have hQ : 0 < (classModulus w:ℝ) := Nat.cast_pos.mpr (classModulus_pos w)
  have hp : 0 < (⌊R⌋₊:ℝ) := lt_of_lt_of_le (by positivity) hr
  have hL : 0 < ((cubesIn (centredBox e R) m).card:ℝ) := Nat.cast_pos.mpr hcard
  have he : volumeRatio e m R * classMain K S (cubeResidues K w b) =
      volume.real (classBody e w b R) * ((dedekindZeta_residue K)⁻¹ ^ S.card *
        (∏' p, latticeFactor K w S b p)) / ((cubesIn (centredBox e R) m).card:ℝ) := by
    rw [volumeRatio,classMain,card_residues,Nat.cast_pow,latticeFactor_product,classBody,
      affineBody_volume _ hQ hp]
    change _ * (_ / (classModulus w:ℝ)^(dK*(m+1))) = _
    ring
  rw [he,primeClassMoment_eq_lattice,latticeMoment,← sub_div,abs_div,abs_of_pos hL,
    div_le_iff₀ hL,mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left hsize (by positivity))

end SarnakK.PrimeClasses
