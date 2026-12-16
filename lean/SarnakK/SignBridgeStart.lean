module

public import SarnakK.SignBridgeDamp
public import SarnakK.OverlapPhases

/-!
# Loss from compensating the mass on initial rows

The omitted sites cost only the original annular tail. On every
retained site the loss is at most twice the relative variation
times the top mark.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open scoped BigOperators
variable {I J : Type} [Fintype I] [Fintype J]
    {U V T Ω : Finset (𝓞 K)} {η B : ℝ}

theorem damp_loss (χ : I ↪ 𝓞 K) (f : I → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (hv : V ⊆ U) (hu : U ⊆ Ω) (he : 0 ≤ η)
    {q : 𝓞 K → ℝ} (hq : ∀ n ∈ U, q n ≤ 1 ∧ 1-q n ≤ η)
    (hw : (𝔼 i, markAt T (χ i)) ≤ B) :
    (𝔼 i, markAt T (χ i) * (weight .liouville (χ i) * f i)) ≤
      (pairing Ω (top T) (initial χ U (damp χ U q f))).re + η*B + outsideCost χ T V := by
  refine le_trans ?_ (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hw he) _) _)
  rw [pairing_initial _ _ _ _ hu,outsideCost,Finset.mul_expect,
    ← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun i _ => ?_
  have ht := markAt_nonneg T (χ i)
  have hp : weight .liouville (χ i) * f i ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf i)).trans (abs_weight_le_one _ _)
  by_cases hn : χ i ∈ U
  · simp only [hn,ite_true,damp]
    refine le_add_of_le_of_nonneg ?_ (by split; exact le_rfl; exact ht)
    rw [← sub_le_iff_le_add']
    calc
      _ = (1-q (χ i)) * (weight .liouville (χ i) * f i) * markAt T (χ i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (sub_nonneg.mpr (hq _ hn).1) hp).trans (hq _ hn).2) ht
  rw [ite_eq_right hn,ite_eq_right (mt (@hv _) hn),zero_add]
  exact (mul_le_of_le_one_right ht hp).trans (le_add_of_nonneg_left (mul_nonneg he ht))

theorem rotate_damp (χ : (I × J) ↪ 𝓞 K) (φ : I → J → ℂ)
    (hφ : ∀ i j, ‖φ i j‖ ≤ 1) (hv : V ⊆ U) (hu : U ⊆ Ω) (he : 0 ≤ η)
    {q : 𝓞 K → ℝ} (hq : ∀ n ∈ U, q n ≤ 1 ∧ 1-q n ≤ η)
    (hw : (𝔼 i, markAt T (χ i)) ≤ B) :
    ∃ a : I → ℂ, (∀ i, ‖a i‖ = 1) ∧
      (𝔼 i, ‖𝔼 j, (markAt T (χ (i,j)) : ℂ) *
        ((weight .liouville (χ (i,j)) : ℂ) * φ i j)‖) ≤
      (pairing Ω (top T) (initial χ U (damp χ U q (rotated a φ)))).re +
        η*B + outsideCost χ T V := by
  have h (i : I) := Overlap.unit_phase (𝔼 j, (markAt T (χ (i,j)) : ℂ) *
    ((weight .liouville (χ (i,j)) : ℂ) * φ i j))
  choose a ha heq using h
  refine ⟨a,ha,le_trans ?_ (damp_loss χ _ (rotated_le (fun i => (ha i).le) hφ)
    hv hu he hq hw)⟩
  rw [average_rows]
  refine le_of_eq (Finset.expect_congr rfl fun i _ => ?_)
  exact ((rotate_row (fun j => markAt T (χ (i,j))) (fun j => weight .liouville (χ (i,j)))
    (a i) (φ i)).trans (congrArg Complex.re (heq i))).symm

end SarnakK.WeightedDescent.Harmonic
