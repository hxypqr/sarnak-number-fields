module

public import SarnakK.RowSignClasses
public import SarnakK.RowSignPrice

/-!
# Quantitative transfer from residue estimates to mixed moments
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

open Hecke
variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K

local instance mixedRing (p : Small w) : Fintype (ModRing K p.val) :=
  @Fintype.ofFinite _ (modRing_finite K (small_prime p).pos)

def classCost (K : Type) [Field K] [NumberField K] (m w : ℕ) : ℝ :=
  (classModulus w:ℝ) ^ (Module.finrank ℚ K*(m+1)) * (scalarCost K w) ^ (2^m:ℕ)

theorem classCost_pos (K : Type) [Field K] [NumberField K] (m w : ℕ) :
    0 < classCost K m w := by
  have := classModulus_pos w
  have := zero_lt_one.trans_le (scalarCost_one K w)
  unfold classCost
  positivity

theorem classCost_tower (K : Type) [Field K] [NumberField K] (m : ℕ)
    {W : ℕ → ℕ} (h : TowerBound W) : RealTowerBound (fun n => classCost K m (W n)) := by
  have hq : RealTowerBound (fun n => (classModulus (W n):ℝ)) :=
    ⟨_,modulus_tower h,fun _ => le_rfl⟩
  have ha (n) : 0 ≤ scalarCost K (W n) := zero_le_one.trans (scalarCost_one _ _)
  exact (hq.pow (fun _ => by positivity) _).mul
    ((scalarCost_tower K h).pow ha _) (fun n => pow_nonneg (ha n) _)

private theorem weight_le (S : Finset (Finset (Fin m))) (a : Residues K w m) :
    |(dedekindZeta_residue K)⁻¹ ^ S.card * factor K S a| ≤ scalarCost K w ^ (2^m:ℕ) := by
  have hS : S.card ≤ 2^m := by simpa using Finset.card_le_univ S
  rw [abs_mul,abs_pow]
  refine (mul_le_mul_of_nonneg_left (factor_le S a) (by positivity)).trans ?_
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity)
    (show _ ≤ scalarCost K w from le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (scalarCost_one K w) hS)

private theorem class_sum (w : ℕ) (S : Finset (Finset (Fin m))) :
    (∑ a : Residues K w m, classMain K S a *
      ((dedekindZeta_residue K)⁻¹ ^ Sᶜ.card * factor K Sᶜ a)) = primeModelMain K m w S := by
  let c := (dedekindZeta_residue K)⁻¹
  let N := (Fintype.card (Residues K w m) : ℝ)
  have hcard : S.card + Sᶜ.card = 2 ^ m := by
    simpa only [Fintype.card_finset,Fintype.card_fin] using Finset.card_add_card_compl S
  have he (a : Residues K w m) :
      classMain K S a * (c ^ Sᶜ.card * factor K Sᶜ a) =
        c ^ (2 ^ m : ℕ) * (factor K Finset.univ a / N) * eulerTail K S w := by
    rw [classMain,← hcard,pow_add,← factor_compl K S a]
    unfold c N
    ring
  change (∑ a : Residues K w m, classMain K S a *
      (c ^ Sᶜ.card * factor K Sᶜ a)) = _
  simp only [he,← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_div]
  unfold primeModelMain
  rw [← factor_average,Fintype.expect_eq_sum_div_card]

theorem quantitative_mixed (B : Finset (𝓞 K)) (w : ℕ) (S : Finset (Finset (Fin m)))
    {v E : ℝ} (hE : 0 ≤ E)
    (h : ∀ a : Residues K w m, |primeClassMoment K B S a - v * classMain K S a| ≤ E) :
    |mixedCubeMoment B m principalMangoldt (primeModel K w) S - v * primeModelMain K m w S| ≤
      E * classCost K m w := by
  rw [decompose,← class_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Residues K w m, E * scalarCost K w ^ (2^m:ℕ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_assoc v,← sub_mul,abs_mul]
      exact mul_le_mul (h a) (weight_le _ _) (abs_nonneg _) hE
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_residues,Nat.cast_pow,classCost]
      change (classModulus w:ℝ) ^ (dK*(m+1)) * _ = _
      ring

end SarnakK.PrimeClasses
