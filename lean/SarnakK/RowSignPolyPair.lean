module

public import SarnakK.RowSignPolyFn

/-!
# Polynomial growth degree of the left error recovered from a two-step comparison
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

def PolyPair (d : ℕ) (f : V → (Fin r → ℝ) × ℝ) : Prop :=
  (∀ i, PolyFn d (fun t => (f t).1 i)) ∧ PolyFn d (fun t => (f t).2)

theorem Model.pair {H : ℝ} (h : Model A I z H) {x : 𝓞 K} (hx : x ∈ I) (a : 𝓞 K) :
    PolyPair A.d (A.g x ∘ timeMul e a) := by
  constructor
  · intro i
    obtain ⟨p,hp,_,he⟩ := h.horizontal x hx i
    exact ⟨realPull e a p,(realPull_degree _ _ _).trans hp,fun t =>
      (he _).trans (realPull_eval e a p t).symm⟩
  exact ⟨realPull e a (z x),(realPull_degree _ _ _).trans (h.central x hx).1,fun t =>
    ((h.central x hx).2 _).trans (realPull_eval e a _ t).symm⟩

theorem PolyPair.right {u : Fin r → ℤ} {p : Poly} (h : p.totalDegree ≤ d) :
    PolyPair d (TwoStep.right (column u) (intEval p)) :=
  ⟨fun _ => PolyFn.const _ _,realPoly p,(realPoly_degree _).trans h,fun t =>
    (realPoly_eval p t).symm⟩

theorem PolyPair.solve (B : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) →ₗ[ℝ] ℝ)
    {g h E R : V → (Fin r → ℝ) × ℝ}
    (h₁ : PolyPair d g) (h₂ : PolyPair d h) (h₃ : PolyPair d R)
    (he : Compares B g h E R) : PolyPair (d+d) E := by
  have hu (i : Fin r) : PolyFn d (fun t => (E t).1 i) := by
    have hu : (fun t => (E t).1 i) = fun t => (g t).1 i - (h t).1 i - (R t).1 i := by
      ext t
      rw [he]
      simp only [TwoStep.mul,Pi.add_apply]
      ring
    rw [hu]
    exact ((h₁.1 i).sub (h₂.1 i)).sub (h₃.1 i)
  have hu' : (fun t => (E t).2) = fun t =>
      (g t).2 - (h t).2 - (R t).2 - B (E t).1 (h t).1 - B ((E t).1 + (h t).1) (R t).1 := by
    ext t
    rw [he]
    simp only [TwoStep.mul]
    ring
  refine ⟨fun i => (hu i).mono (Nat.le_add_right _ _),?_⟩
  rw [hu']
  exact ((((h₁.2.sub h₂.2).sub h₃.2).mono (Nat.le_add_right _ d)).sub
    (PolyFn.bilinear B (x := fun t => (E t).1) (y := fun t => (h t).1) hu h₂.1)).sub
    (PolyFn.bilinear B (x := fun t => (E t).1 + (h t).1) (y := fun t => (R t).1)
      (fun i => (hu i).add (h₂.1 i)) h₃.1)

theorem LocalBook.poly (h : LocalBook W A G T) {H : ℝ} (hm : Model A I z H)
    (a : (↥I × ↥P) × (↥I × ↥P)) (ha : a ∈ G) : PolyPair (A.d+A.d) (W.E a) :=
  PolyPair.solve A.law.B (hm.pair a.1.1.property _) (hm.pair a.2.1.property _)
    (PolyPair.right (h.degree a ha)) (h.compare a ha)

end SarnakK.SimLift
