module

public import SarnakK.RealizeKPeriodicSymp

/-!
# A fourth-moment estimate for freely varying linear tests
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {G : Type} [AddCommGroup G] [Fintype G] {δ : ℝ}

namespace LinearTests

theorem average_fourth {I : Type} [Fintype I] [Nonempty I] (g : I → ℝ) :
    (𝔼 i, g i)^4 ≤ 𝔼 i, (g i)^4 := by
  simp_rw [show (4:ℕ) = 2*2 from rfl,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (square_average g) 2).trans (square_average _)

variable (f : G → ℂ) (ψ : G → AddChar G ℂ) (w : G → ℂ)

def test (y h : G) := w h * f (y+h) * ψ h y

theorem test_pair (h k : G) :
    (𝔼 y, test f ψ w y h * conj (test f ψ w y k)) =
      (w h * conj (w k) * (ψ h-ψ k) (-k)) *
        coefficient (multiplicativeDiff f (h-k)) (ψ h-ψ k) := by
  rw [coefficient,Finset.mul_expect]
  refine Fintype.expect_equiv (Equiv.addRight k) _ _ fun y => ?_
  rw [Equiv.coe_addRight,multiplicativeDiff,show y+k+(h-k) = y+h by abel,
    AddChar.map_add_eq_mul]
  have hz : (ψ h-ψ k) k * (ψ h-ψ k) (-k) = 1 := by
    rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
  rw [test,test,map_mul,map_mul]
  calc
    _ = w h * conj (w k) * (f (y+h)*conj (f (y+k))) *
        (ψ h-ψ k) y * ((ψ h-ψ k) k * (ψ h-ψ k) (-k)) := by
      rw [hz,mul_one,Periodic.sub_apply]
      ring
    _ = _ := by ring

theorem test_fourth (hw : ∀ h, ‖w h‖ ≤ 1) (h k : G) :
    ‖𝔼 y, test f ψ w y h * conj (test f ψ w y k)‖^4 ≤
      gowersPower 1 (multiplicativeDiff f (h-k)) := by
  rw [test_pair,norm_mul,norm_mul,AddChar.norm_apply,mul_one,fourth_moment]
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (bounded_product (hw h) (hw k))) _) ?_
  exact Finset.single_le_sum (f:=fun χ => ‖coefficient (multiplicativeDiff f (h-k)) χ‖^4)
    (fun _ _ => by positivity) (Finset.mem_univ _)

theorem test_control (hw : ∀ h, ‖w h‖ ≤ 1) (b : G → ℂ) (hb : ∀ y, ‖b y‖ ≤ 1) :
    ‖𝔼 y, (𝔼 h, test f ψ w y h)*b y‖^8 ≤ gowersPower 2 f := by
  rw [show (8:ℕ) = 2*4 from rfl,pow_mul]
  have hs := strip_factor hb (test f ψ w)
  conv_rhs at hs =>
    arg 1
    rw [Finset.expect_comm]
    arg 2; ext i
    rw [Finset.expect_comm]
  refine (pow_le_pow_left₀ (sq_nonneg _) (hs.trans (double_norm _)) 4).trans
    ((average_fourth _).trans ?_)
  refine le_trans (b:=𝔼 h, 𝔼 k, gowersPower 1 (multiplicativeDiff f (h-k))) ?_ ?_
  · exact Finset.expect_le_expect fun h _ => (average_fourth _).trans
      (Finset.expect_le_expect fun k _ => test_fourth f ψ w hw h k)
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun k _ => ?_
  have he : (𝔼 h, gowersPower 1 (multiplicativeDiff f (h-k))) = gowersPower 2 f := by
    change _ = 𝔼 h, gowersPower 1 (multiplicativeDiff f h)
    simp only [sub_eq_add_neg]
    exact Fintype.expect_equiv (Equiv.addRight (-k)) _ _ fun _ => rfl
  exact he.le

end LinearTests

end SarnakK.Hecke.CoordinateInverse.Derivative
