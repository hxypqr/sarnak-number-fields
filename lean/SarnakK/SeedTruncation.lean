module

public import SarnakK.SeedRows

/-!
# Deleting queries without changing the denominator

On retained divisors the error is the actual prediction error. A deleted
divisor contributes at most one, since the predictor takes values in the
unit interval. This estimate uses the cardinality before deletion.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open scoped Classical

variable {K : Type} [DecidableEq K]

theorem truncated_jensen {D A : Finset K} (hD : D ⊆ A) (hA : A.Nonempty)
    {x : ℝ} (hx : |x| ≤ 1) (b : K → ℝ) :
    (A.card : ℝ) * (x - truncated D b A.card)^2 ≤
      (∑ d ∈ D, (x - b d)^2) + (A \ D).card := by
  let g (d : K) := if d ∈ D then b d else 0
  have hs : (∑ d ∈ A, g d) = ∑ d ∈ D, b d := by
    simp only [g,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hD]
  have hsum : (∑ d ∈ A, (x - g d)^2) ≤ (∑ d ∈ D, (x - b d)^2) + (A \ D).card := by
    rw [← Finset.sum_sdiff hD,add_comm]
    refine add_le_add (Finset.sum_congr rfl fun d hd => by simp [g,hd]).le ?_
    have hdx : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
    calc
      _ ≤ ∑ _d ∈ A \ D, (1:ℝ) := Finset.sum_le_sum fun d hd => by
        simpa [g,(Finset.mem_sdiff.mp hd).2] using hdx
      _ = _ := by simp
  have hc := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun d => x - g d)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  rw [Finset.sum_sub_distrib,hs,Finset.sum_const,nsmul_eq_mul] at hc
  have hp : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  apply le_trans _ hsum
  apply le_of_mul_le_mul_left _ hp
  exact le_trans (le_of_eq (by unfold truncated; field_simp)) hc

variable [Field K] {J V : Finset K}

theorem Record.truncation (r : Record J V) (f : K → Bool) (F : K → ℝ)
    (A : K → Finset K) (hA : ∀ i ∈ r.active, (A i).Nonempty)
    (hD : ∀ i ∈ r.active, r.D i ⊆ A i) (hw : ∀ i ∈ r.active, r.w i = (A i).card)
    (hx : ∀ i ∈ r.active, |F i| ≤ 1) :
    r.loss f F ≤ ∑ i ∈ r.active, r.ρ i / r.w i *
      ((∑ d ∈ r.D i, (F i - r.a i d f)^2) + (A i \ r.D i).card) := by
  unfold loss
  refine Finset.sum_le_sum fun i hi => ?_
  have hp : 0 < ((A i).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hA i hi))
  rw [hw i hi]
  have h := truncated_jensen (hD i hi) (hA i hi) (hx i hi) (fun d => r.a i d f)
  exact le_trans (le_of_eq (by rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']))
    (mul_le_mul_of_nonneg_left h (div_nonneg (r.pos i hi) hp.le))

end SarnakK.Sampling
