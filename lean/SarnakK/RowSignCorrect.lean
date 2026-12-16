module

public import SarnakK.RowSignPolynomialCRT
public import SarnakK.RowSignMarks

/-!
# Preservation of every smooth error on correction of the central coordinate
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

open TwoStep
open ColourMatrix (column)
variable {r d : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "Zr" => (Fin r → ℤ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

variable {e : Coordinates K}

variable {A : Stage e r} {x y z a b c p q : 𝓞 K} {T : ℝ} {k : ℕ}
    {E F : (Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ}
    {u v : Fin r → ℤ} {D P : MvPolynomial (Fin (Module.finrank ℚ K)) ℤ}

def Stage.correct (A : Stage e r) (p : 𝓞 K) (hp : p ≠ 0) (τ : 𝓞 K → Poly) :
    Stage e r where
  law := A.law
  h := A.h
  pos := A.pos
  d := A.d
  M := A.M*p
  nonzero := mul_ne_zero A.nonzero hp
  g x t := ((A.g x t).1,(A.g x t).2 + intEval (τ x) t)

variable {τ : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℤ}

theorem Stage.correct_free (A : Stage e r) (hp : p ≠ 0) (τ : 𝓞 K → Poly) :
    (A.correct p hp τ).Free x T k ↔ A.Free x T k := Iff.rfl

theorem Stage.correct_clear (A : Stage e r) (hp : p ≠ 0) (τ : 𝓞 K → Poly) :
    (A.correct p hp τ).Clear x a T k ↔ A.Clear x a T k := Iff.rfl

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1200000 in
theorem Link.correct (H : Link A x a y b E u D T k) (hp : p ≠ 0)
    (hl : PolyLevel e A.d (A.M*p) (adjustPoly e b a (τ x) (τ y) D)) :
    Link (A.correct p hp τ) x a y b E u (adjustPoly e b a (τ x) (τ y) D) T k := by
  refine ⟨⟨hl,?_⟩,H.control⟩
  intro t
  have h := H.compare.eqn t
  have hx := congrArg Prod.fst h
  refine Prod.ext hx ?_
  have hz := congrArg Prod.snd h
  simp only [Function.comp_apply,Stage.correct,TwoStep.mul,right,intEval,
    adjustPoly,map_sub,map_add,Horizontal.pull_eval] at hz ⊢
  rw [hz]
  ring

end SarnakK.SimLift
