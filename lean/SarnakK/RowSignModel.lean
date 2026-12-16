module

public import SarnakK.RowSignPreserve
public import SarnakK.RowSignBand
public import SarnakK.RowSignUnit

/-!
# Polynomial vertex models and the local edge hypothesis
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

/-- The horizontal coordinate size is imposed on the original
coefficients. No upper bound on the central coefficients is assumed. -/
structure Model (A : Stage e r) (I : Finset (𝓞 K)) (z : 𝓞 K → PolyR) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  central : ∀ x ∈ I, (z x).totalDegree ≤ A.d ∧ ∀ t, (A.g x t).2 = eval t (z x)
  horizontal : ∀ x ∈ I, ∀ i : Fin r, ∃ v : PolyR,
    v.totalDegree ≤ A.d ∧ (∀ m, |v.coeff m| ≤ H) ∧ ∀ t, (A.g x t).1 i = eval t v

structure LocalBook (W : EdgeBook e r I P) (A : Stage e r) (G : Arcs I P) (T : ℝ) : Prop where
  initial : A.M = 1
  one : 1 ≤ T
  degree : ∀ a ∈ G, (W.D a).totalDegree ≤ A.d
  compare : ∀ a ∈ G, Compares A.law.B
    (A.g a.1.1.val ∘ timeMul e a.1.2.val) (A.g a.2.1.val ∘ timeMul e a.2.2.val) (W.E a)
    (right (column (W.u a)) (intEval (W.D a)))
  small : ∀ a ∈ G, Small (A.window a.1.1.val a.1.2.val) T (W.E a)

theorem LocalBook.comparison (h : LocalBook W A G T) (a : (↥I × ↥P) × (↥I × ↥P))
    (ha : a ∈ G) :
    Compare e A.law A.d A.M (A.g a.1.1.val) (A.g a.2.1.val) a.1.2.val a.2.2.val
      (W.E a) (W.u a) (W.D a) :=
  ⟨by rw [h.initial]; exact PolyLevel.one (h.degree a ha), h.compare a ha⟩

theorem Model.value {H : ℝ} (h : Model A I z H) {R : ℝ} (hR : 1 ≤ R) {x : 𝓞 K}
    (hx : x ∈ I) {t : V} (ht : ‖t‖ ≤ R) :
    ‖(A.g x t).1‖ ≤ termCount J A.d * H * R^A.d := by
  have hp := termCount_pos J A.d
  have hn := h.nonneg
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  obtain ⟨v,hd,hv,he⟩ := h.horizontal x hx i
  rw [he,Real.norm_eq_abs]
  exact coefficient_bound hd hn hR hv ht

end SarnakK.SimLift
