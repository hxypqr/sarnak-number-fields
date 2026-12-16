module

public import SarnakK.RowSignChoice

/-!
# Iteration of simultaneous lifting with unchanged smooth factors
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

variable {I P : Finset (𝓞 K)}

/-- The edge witnesses are fixed once, before any labels are chosen. -/
structure EdgeBook (e : Coordinates K) (r : ℕ) (I P : Finset (𝓞 K)) where
  E : ((↥I × ↥P) × (↥I × ↥P)) →
    (Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ
  u : ((↥I × ↥P) × (↥I × ↥P)) → Fin r → ℤ
  D : ((↥I × ↥P) × (↥I × ↥P)) → MvPolynomial (Fin (Module.finrank ℚ K)) ℤ

def EdgeBook.Valid (W : EdgeBook e r I P) (A : Stage e r) (G : Arcs I P)
    (T : ℝ) (k : ℕ) : Prop :=
  ∀ t ∈ G, Link A t.1.1.val t.1.2.val t.2.1.val t.2.2.val (W.E t) (W.u t) (W.D t) T k

def EdgeBook.adjust (W : EdgeBook e r I P) (τ : 𝓞 K → Poly) : EdgeBook e r I P :=
  {W with D := fun t =>
    adjustPoly e t.2.2.val t.1.2.val (τ t.1.1.val) (τ t.2.1.val) (W.D t)}

variable {A : Stage e r} {G H : Arcs I P} {marks : 𝓞 K → Finset ℕ}
    {c : ↥P} {S : 𝓞 K → Finset (↥I × ↥P)} {T T' : ℝ} {k k' : ℕ}
    {W : EdgeBook e r I P}

theorem EdgeBook.Valid.onGraph (h : W.Valid A G T k) (ht : T ≤ T') (hk : k ≤ k') :
    OnGraph A G T' k' :=
  fun t ht' => ⟨_,_,_,(h t ht').mono ht hk⟩

theorem EdgeBook.adjust_zero (W : EdgeBook e r I P) :
    W.adjust 0 = W := by simp [adjust,SimLift.adjust_zero]

theorem EdgeBook.adjust_add (W : EdgeBook e r I P) (τ σ : 𝓞 K → Poly) :
    (W.adjust τ).adjust σ = W.adjust (τ+σ) := by simp [adjust,SimLift.adjust_add]

theorem Stage.correct_add (A : Stage e r) (p q : 𝓞 K) (hp : p ≠ 0) (hq : q ≠ 0)
    (τ σ : 𝓞 K → Poly) :
    (A.correct p hp τ).correct q hq σ = A.correct (p*q) (mul_ne_zero hp hq) (τ+σ) := by
  simp [correct,mul_assoc,add_assoc,intEval]

theorem Stage.correct_zero (A : Stage e r) : A.correct 1 one_ne_zero 0 = A := by
  simp [correct,intEval]

end SarnakK.SimLift
