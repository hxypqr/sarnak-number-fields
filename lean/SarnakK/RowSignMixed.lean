module

public import SarnakK.RowSignSubgroup

/-!
# Mixed differences and an elementary finite-group cube inequality
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G]

def crossDiff (f g : G → ℂ) (h x : G) : ℂ := f (x+h) * conj (g x)

theorem multiplicativeDiff_cross (f g : G → ℂ) (h k : G) :
    multiplicativeDiff (crossDiff f g h) k =
      crossDiff (multiplicativeDiff f k) (multiplicativeDiff g k) h := by
  funext x
  simp only [multiplicativeDiff,crossDiff,map_mul,starRingEnd_self_apply,add_right_comm x k h]
  ring

variable [Fintype G]

theorem mean_sq_diff (u : G → ℂ) :
    ‖𝔼 x, u x‖ ^ 2 = (𝔼 k, 𝔼 x, multiplicativeDiff u k x).re := by
  have ht (x : G) : (𝔼 k, u (x+k)) = 𝔼 y, u y :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  have hc : (𝔼 x, conj (u x)) = conj (𝔼 x, u x) := by
    simp only [Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  rw [Finset.expect_comm]
  simp only [multiplicativeDiff,← Finset.expect_mul,ht,← Finset.mul_expect,hc,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]

theorem crossDiff_pair (f g : G → ℂ) :
    (𝔼 h, ‖𝔼 x, crossDiff f g h x‖ ^ 2) =
      cosetPair (fun k => 𝔼 x, multiplicativeDiff f k x)
        (fun k => 𝔼 x, multiplicativeDiff g k x) := by
  simp only [mean_sq_diff,multiplicativeDiff_cross,cosetPair,← Complex.re_expect]
  apply congrArg Complex.re
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun k _ => ?_
  rw [Finset.expect_comm]
  have ht (x : G) : (𝔼 h, multiplicativeDiff f k (x+h)) =
      𝔼 y, multiplicativeDiff f k y :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  have hc : (𝔼 x, conj (multiplicativeDiff g k x)) =
      conj (𝔼 x, multiplicativeDiff g k x) := by
    simp only [Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  simp only [crossDiff,← Finset.expect_mul,ht,← Finset.mul_expect,hc]

/-- The off-diagonal terms are controlled by the two diagonal terms
at the next order. No estimate depending on the group order is used. -/
theorem crossDiff_power (n : ℕ) (f g : G → ℂ) :
    2 * (𝔼 h, gowersPower n (crossDiff f g h)) ≤
      gowersPower (n+1) f + gowersPower (n+1) g := by
  induction n generalizing f g with
  | zero =>
    simp only [gowersPower,crossDiff_pair]
    exact (cosetPair_pythagoras _ _).trans_eq (by rw [cosetPair_self,cosetPair_self])
  | succ n ih =>
    conv_lhs => simp only [gowersPower,multiplicativeDiff_cross]
    rw [Finset.expect_comm,Finset.mul_expect]
    refine (Finset.expect_le_expect (fun k _ => ih (multiplicativeDiff f k)
      (multiplicativeDiff g k))).trans_eq ?_
    rw [Finset.expect_add_distrib]
    rfl

end SarnakK
