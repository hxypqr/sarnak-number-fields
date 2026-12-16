module

public import SarnakK.RowSignModel

/-!
# Bounding the polynomial residual without any prior central coefficient bound
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

variable {A : Stage e r} {W : EdgeBook e r I P}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {T E : ℝ} {k : ℕ}

open TwoStep

def centralCost (B X Y : ℝ) : ℝ :=
  X + B*X*Y + B*(X+Y)*(X+2*Y)

theorem centralCost_nonneg {B X Y : ℝ} (hb : 0 ≤ B) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ centralCost B X Y := by unfold centralCost; positivity

theorem difference_bound (L : SkewLaw r)
    (g h E R : (Fin r → ℝ) × ℝ) (he : g = TwoStep.mul L.B (TwoStep.mul L.B E h) R)
    {X Y : ℝ} (hE : ‖E‖ ≤ X) (hg : ‖g.1‖ ≤ Y) (hh : ‖h.1‖ ≤ Y) :
    |g.2 - h.2 - R.2| ≤ centralCost L.scale X Y := by
  have hx := (norm_nonneg _).trans hE
  have hy := (norm_nonneg _).trans hg
  have hb := L.pos
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hE
  have hu : ‖E.1 + h.1‖ ≤ X + Y := (norm_add_le _ _).trans (add_le_add hE.1 hh)
  have hr : ‖R.1‖ ≤ X + 2*Y := by
    have he' : g.1 = E.1 + h.1 + R.1 := congrArg Prod.fst he
    have h' : R.1 = g.1 - (E.1+h.1) := by rw [he']; abel
    rw [h']
    exact (norm_sub_le _ _).trans ((add_le_add hg hu).trans_eq (by ring))
  have h₁ : |L.B E.1 h.1| ≤ L.scale*X*Y := (L.bound _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hE.1 hb) hh (norm_nonneg _) (by positivity))
  have h₂ : |L.B (E.1+h.1) R.1| ≤ L.scale*(X+Y)*(X+2*Y) := (L.bound _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hu hb) hr (norm_nonneg _) (by positivity))
  have hz : g.2 - h.2 - R.2 = E.2 + L.B E.1 h.1 + L.B (E.1+h.1) R.1 := by
    rw [he]
    simp only [TwoStep.mul]
    ring
  rw [hz]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hE.2 h₁)) h₂)

theorem Link.defect_value {x y p q : 𝓞 K} {F : V → (Fin r → ℝ) × ℝ} {u : Fin r → ℤ}
    {Z : Poly} (h : Link A x q y p F u Z T k)
    {H : ℝ} (hm : Model A I z H) (hx : x ∈ I) (hy : y ∈ I)
    (t : V) {X Y : ℝ} (hE : ‖F t‖ ≤ X)
    (hg : ‖(A.g x (timeMul e q t)).1‖ ≤ Y)
    (hh : ‖(A.g y (timeMul e p t)).1‖ ≤ Y) :
    |eval t (defect e p q (z x) (z y) Z)| ≤ centralCost A.law.scale X Y := by
  rw [defect,map_sub,map_sub,realPull_eval,realPull_eval,realPoly_eval,
    ← (hm.central x hx).2,← (hm.central y hy).2]
  exact difference_bound A.law _ _ _ _ (h.compare.eqn t) hE hg hh

end SarnakK.SimLift
