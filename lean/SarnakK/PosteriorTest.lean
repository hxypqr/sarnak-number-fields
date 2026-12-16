module

public import SarnakK.MessageEntropy

/-!
# Averaging over finite conditional laws

Testing a posterior against data constant on the observed fibers gives
the original expectation. A refinement preserves absolute continuity
on positive-mass fibers. These two facts allow logarithmic tests even
when some alphabet symbols never occur.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open scoped Classical

variable {X A O R : Type} [Fintype X]

theorem posterior_congr (p : X → ℝ) (a : X → A) (o : X → O)
    {x y : X} (he : o x = o y) : posterior p a o x = posterior p a o y := by
  funext v
  unfold posterior fiberMass
  rw [he]

theorem posterior_positive (p : X → ℝ) (a : X → A) (o : X → O) (r : X → R)
    (hp : ∀ y, 0 ≤ p y) (hr : ∀ x y, r x = r y → o x = o y)
    {x : X} (hx : 0 < p x) (v : A) (hv : 0 < posterior p a r x v) :
    0 < posterior p a o x v := by
  unfold posterior at hv ⊢
  have hh := (lt_div_iff₀ (fiberMass_pos p r hp hx)).mp hv
  rw [zero_mul] at hh
  refine div_pos (hh.trans_le (Finset.sum_le_sum fun y _ => ?_)) (fiberMass_pos p o hp hx)
  by_cases h : r y = r x
  · rw [ite_eq_left h,ite_eq_left (hr _ _ h)]
  rw [ite_eq_right h]
  split_ifs <;> first | exact hp y | exact le_rfl

theorem posterior_test (p : X → ℝ) (a : X → A) (o : X → O) (hp : ∀ y, 0 ≤ p y)
    (v : A) (g : X → ℝ) (hg : ∀ x y, o x = o y → g x = g y) :
    (∑ x, p x * posterior p a o x v * g x) =
      ∑ x, (if a x = v then p x else 0) * g x := by
  simp only [posterior,Finset.sum_div,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  let c := if a y = v then p y else 0
  calc
    _ = ∑ x, (if o x = o y then p x else 0) * (c / fiberMass p o y) * g y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : o x = o y
      · have he : fiberMass p o x = fiberMass p o y := by unfold fiberMass; rw [h]
        rw [ite_eq_left h.symm,ite_eq_left h,he,hg x y h]
      · simp [h,Ne.symm h]
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      change fiberMass p o y * (c / fiberMass p o y) * g y = c * g y
      rcases (hp y).eq_or_lt with h | h
      · simp [c,← h]
      rw [mul_div_cancel₀ _ (fiberMass_pos p o hp h).ne']

variable [Fintype A]

theorem posterior_transfer (p : X → ℝ) (a : X → A) (o : X → O) (hp : ∀ y, 0 ≤ p y)
    (g : X → A → ℝ) (hg : ∀ x y, o x = o y → g x = g y) :
    (∑ x, p x * ∑ v, posterior p a o x v * g x v) = ∑ x, p x * g x (a x) := by
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  calc
    _ = ∑ v, ∑ x, (if a x = v then p x else 0) * g x v :=
      Finset.sum_congr rfl fun v _ => posterior_test p a o hp v (fun x => g x v)
        (fun x y he => congrFun (hg x y he) v)
    _ = _ := by
      rw [Finset.sum_comm]
      simp [ite_mul]

theorem entropy_decrement (p : X → ℝ) (a : X → A) (o : X → O) (r : X → R)
    (hp : ∀ y, 0 ≤ p y) (hr : ∀ x y, r x = r y → o x = o y) :
    conditionalEntropy p a o - conditionalEntropy p a r =
      ∑ x, p x * ∑ v, posterior p a r x v *
        Real.log (posterior p a r x v / posterior p a o x v) := by
  let g (x : X) (v : A) := Real.log (posterior p a o x v)
  have hg (x y : X) (h : o x = o y) : g x = g y := by
    funext v
    unfold g
    rw [posterior_congr p a o h]
  have hcross := (posterior_transfer p a o hp g hg).trans
    (posterior_transfer p a r hp g (fun x y h => hg x y (hr x y h))).symm
  change (∑ x, p x * -(∑ v, posterior p a o x v * g x v)) - _ = _
  simp only [mul_neg,Finset.sum_neg_distrib]
  rw [hcross]
  unfold conditionalEntropy entropy
  rw [← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (hp x).eq_or_lt with h | h
  · simp [← h]
  rw [← mul_neg,← mul_sub,neg_sub_neg,← Finset.sum_sub_distrib]
  refine congrArg (p x * ·) (Finset.sum_congr rfl fun v _ => ?_)
  rcases ((posterior_law p a r hp h).1 v).eq_or_lt with hv|hv
  · rw [← hv]
    ring
  unfold g
  rw [Real.log_div hv.ne' (posterior_positive p a o r hp hr h v hv).ne',mul_sub]

end SarnakK.Information
