module

public import SarnakK.Resample

/-!
# Linear interpolation of a test on the empty set and singleton flags
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V Z : Type} {M : ℝ}

/-- A test depending on the set of hits of one modulus has this value
whenever all sites demand distinct residues of this modulus. -/
def firstApprox (f : Finset V → ℝ) (S : Finset V) : ℝ :=
  f ∅ + ∑ i ∈ S, (f {i} - f ∅)

theorem firstApprox_exact (f : Finset V → ℝ) {S : Finset V} (hS : S.card ≤ 1) :
    firstApprox f S = f S := by
  rcases Nat.eq_zero_or_pos S.card with hz|hp
  · rw [Finset.card_eq_zero.mp hz]
    simp [firstApprox]
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  simp [firstApprox]

theorem firstApprox_error (f : Finset V → ℝ) (hM : 0 ≤ M)
    (hf : ∀ S, |f S| ≤ M) (S : Finset V) :
    |f S - firstApprox f S| ≤ 4 * M * (S.card * ((S.card : ℝ) - 1)) := by
  by_cases hs : S.card ≤ 1
  · rw [firstApprox_exact f hs,sub_self,abs_zero]
    rcases Nat.eq_zero_or_pos S.card with hz|hp
    · simp [hz]
    · simp [show S.card = 1 by omega]
  have he : (2 : ℝ) ≤ S.card := by exact_mod_cast (by omega : 2 ≤ S.card)
  have h : |∑ i ∈ S, (f {i} - f ∅)| ≤ (S.card : ℝ) * (M + M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := S) fun i _ =>
        (abs_sub (f {i}) (f ∅)).trans (add_le_add (hf _) (hf _)))
  unfold firstApprox
  refine (abs_sub _ _).trans ((add_le_add (hf _) ((abs_add_le _ _).trans
    (add_le_add (hf _) h))).trans ?_)
  have hb : 2 + 2 * (S.card : ℝ) ≤ 4 * (S.card * ((S.card : ℝ) - 1)) := by
    nlinarith only [he,sq_nonneg ((S.card : ℝ) - 2)]
  linarith only [mul_le_mul_of_nonneg_left hb hM]

variable [Fintype V]

def hitSet (r z : V → Z) : Finset V := Finset.univ.filter fun i => z i = r i

theorem hitSet_single {r : V → Z} (hr : Function.Injective r) (a : Z) :
    (hitSet r (fun _ => a)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact hr ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

theorem hitSet_pairs (r z : V → Z) :
    ((hitSet r z).card : ℝ) * ((hitSet r z).card - (1 : ℝ)) =
    ∑ i, ∑ j, if i ≠ j ∧ z i = r i ∧ z j = r j then (1 : ℝ) else 0 := by
  let S := hitSet r z
  have hi (i : V) (h : i ∈ S) :
      (∑ j ∈ S, if i = j then 0 else (1 : ℝ)) = (S.card : ℝ) - 1 := by
    have he (j : V) : (if i = j then 0 else (1 : ℝ)) =
        1 - (if i = j then 1 else 0) := by by_cases h : i = j <;> simp [h]
    simp only [he,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
      Finset.sum_ite_eq,ite_eq_left h]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else (1 : ℝ) := by
      rw [Finset.sum_congr rfl hi,Finset.sum_const,nsmul_eq_mul]
    _ = _ := by
      simp only [S,hitSet,Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : z i = r i
      · simp only [h,ite_true,true_and]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h' : i = j <;> by_cases hx : z j = r j <;> simp [h',hx]
      · simp [h]

end SarnakK.RecordFit
