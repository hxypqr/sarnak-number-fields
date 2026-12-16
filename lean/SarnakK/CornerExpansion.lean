module

public import SarnakK.CornerMask
public import SarnakK.CornerBits

/-!
# An arbitrary bounded table of the visible vertex colours
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {n : ℕ}

variable {α : Type} [Fintype α] {β : Type} [Fintype β]
variable [Fintype G]

theorem against_sum (L : List (Law G)) (f : G → ℂ) (D : β → List G → G → ℂ) :
    against L f (fun t x => ∑ i, D i t x) = ∑ i, against L f (D i) := by
  simp only [against,Law.avg,Finset.mul_sum,Complex.re_sum,Finset.expect_sum_comm]

theorem against_abs (n : ℕ) (f : G → ℂ) {D : β → List G → G → ℂ}
    (hd : ∀ i, Dual (n+1) (D i)) {a : ℝ} (ha : 0 ≤ a)
    (hf : gowersPower n f ≤ a^(2^(n+1) : ℕ)) :
    |against (draws G (n+1)) f (fun t x => ∑ i, D i t x)| ≤
      (Fintype.card β:ℝ)*a := by
  rw [against_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : β, a := Finset.sum_le_sum fun i _ => by
      exact le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^(n+1) ≠ 0) ha
        ((dual_power (hd i) f).trans hf)
    _ = _ := by simp

set_option maxHeartbeats 500000 in
theorem against_table (f : G → ℂ) (π : G → α) (v : (BitFace (n+1) → α) → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ 1) {B : List G → G → ℂ} (hb : Dual (n+1) B)
    {a : ℝ} (ha : 0 ≤ a) (hf : gowersPower n f ≤ a^(2^(n+1) : ℕ)) :
    |against (draws G (n+1)) f
      (fun t x => B t x * v (faceColours π (n+1) t x))| ≤
      (Fintype.card (BitFace (n+1) → α):ℝ)*a := by
  let D (i : BitFace (n+1) → α) (t : List G) (x : G) :=
    B t x * (v i * (if faceColours π (n+1) t x = i then 1 else 0))
  have hd (i) : Dual (n+1) (D i) :=
    hb.product ((dual_colour π i).coefficient (hv i))
  have he (t : List G) (x : G) : B t x * v (faceColours π (n+1) t x) =
      ∑ i, D i t x := by
    simp [D,mul_ite]
  simp_rw [he]
  exact against_abs n f hd ha hf

end SarnakK.DifferenceLaw
