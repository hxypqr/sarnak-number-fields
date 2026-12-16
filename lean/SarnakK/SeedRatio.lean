module

public import SarnakK.SeedSymmetric

/-!
# Relative tail estimates for the divisor family

Increasing the required number of small primes by j costs a geometric
factor relative to the mass at order m. The comparison does not require
an asymptotic for a factorial.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset
open scoped Classical

variable {α : Type} (S : Finset α) (w : α → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)

include hw

theorem symMass_upper (k : ℕ) :
    ((k:ℝ)+1) * symMass S w (k+1) ≤ (∑ i ∈ S, w i) * symMass S w k := by
  classical
  rw [symMass_succ,mul_comm (∑ i ∈ S, w i),symMass,sum_mul]
  exact sum_le_sum fun A hA => mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i hi _ => hw i hi))
    (prod_nonneg fun i hi => hw i ((mem_powersetCard.mp hA).1 hi))

theorem symMass_ratio (m j : ℕ) :
    symMass S w (m+j) ≤ ((∑ i ∈ S, w i) / ((m:ℝ)+1)) ^ j * symMass S w m := by
  have h0 := sum_nonneg hw
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : 0 < (m:ℝ)+1 := by positivity
    have hmk : (m:ℝ)+1 ≤ ((m+j:ℕ):ℝ)+1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (div_nonneg h0 hp.le))
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
    exact (mul_le_mul_of_nonneg_right hmk (symMass_nonneg S w hw _)).trans
      (symMass_upper S w hw (m+j))

theorem symMass_lower_step {η : ℝ} (he : ∀ i ∈ S, w i ≤ η) (k : ℕ) :
    ((∑ i ∈ S, w i) - k * η) * symMass S w k ≤ ((k:ℝ)+1) * symMass S w (k+1) := by
  classical
  rw [symMass_succ,mul_comm _ (symMass _ _ _),symMass,sum_mul]
  refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun i hi => hw i ((mem_powersetCard.mp hA).1 hi))
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
  have h : (∑ i ∈ A, w i) ≤ k * η := by
    simpa [hc] using (sum_le_sum (s := A) (g := fun _ => η) fun i hi => he i (hs hi))
  linarith only [sum_sdiff hs (f := w),h]

theorem symMass_lower (m : ℕ) {η b : ℝ} (he : ∀ i ∈ S, w i ≤ η)
    (hη : 0 ≤ η) (hb : 0 ≤ b) (h : (m:ℝ) * (b+η) ≤ ∑ i ∈ S, w i) :
    b ^ m ≤ symMass S w m := by
  have hrec (k : ℕ) (hk : k ≤ m) : b ^ k ≤ symMass S w k := by
    induction k with
    | zero => rw [pow_zero,symMass_zero]
    | succ k ih =>
      have hkm : (k:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hk
      have hu : ((k:ℝ)+1) * b ≤ (∑ i ∈ S, w i) - k * η := by
        linarith only [hη,(mul_le_mul_of_nonneg_right hkm (add_nonneg hb hη)).trans h]
      rw [pow_succ']
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
      rw [← mul_assoc]
      exact (mul_le_mul hu (ih (by omega)) (pow_nonneg hb _)
        (le_trans (by positivity) hu)).trans (symMass_lower_step S w hw he k)
  exact hrec m le_rfl

end SarnakK.Seed
