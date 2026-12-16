module

public import SarnakK.KaiKBoxBook
public import SarnakK.KaiKBoxNetwork
public import SarnakK.RealizeKPairVertex

/-!
# The two vertex families in a common skew quotient
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw PrimeTransfer Filter MvPolynomial Horizontal

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

local notation "J" => Fin dK
local notation "V" => (Fin dK → ℝ)

open Malcev SimLift MarkWave MarkWave.NilPair GraphLie

/-- Apply the selected automorphism to the right class only. -/
def sideVertex {P : Presentation} {M : Realization P}
    {s D r a : ℕ} {hM : NilSize M s D} (T : SkewQuotient hM r a)
    {ι : Type} {Z : Finset G} (idx : ↥Z → ι) (g : ι → Fin P.dim → MvPolynomial J ℝ)
    (side : ↥Z → Bool) (φ : M.G ≃* M.G) (z : ↥Z) :=
  vertex M (if side z then T.π else T.π ∘ φ) (g (idx z))

theorem sideVertex_poly (e : Coordinates K) {P : Presentation} {M : Realization P}
    {s D r a b : ℕ} {hM : NilSize M s D} (T : SkewQuotient hM r (D^a))
    {ι : Type} {Z : Finset G} {idx : ↥Z → ι} {g : ι → Fin P.dim → MvPolynomial J ℝ}
    {φ : M.G ≃* M.G} {c : GraphCode (Fin P.dim) (D^b)}
    (hi : Implements hM φ (decode c)) (hD : 1 ≤ D) (hd : P.dim ≤ D)
    (hg : ∀ j i, (g j i).totalDegree ≤ s) (side : ↥Z → Bool) (z : ↥Z) :
    PolyPair (s*(s*s)) (sideVertex T idx g side φ z) := by
  have h₀ : s*s ≤ s*(s*s) := by
    by_cases hs : s = 0
    · simp [hs]
    · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hs)
  obtain ⟨hL,hR⟩ := T.linear.pair hi hD hd
  have h : PolyPair (s*s) (sideVertex T idx g side φ z) := by
    unfold sideVertex
    split
    · exact hL.vertex e (hg _)
    · exact hR.vertex e (hg _)
  exact ⟨fun i => (h.1 i).mono h₀,h.2.mono h₀⟩

/-- Both orientations of the selected network have a comparison with
the same step. The first site of the subcube belongs to both windows. -/
theorem orient_fixed {e : Coordinates K} {P : Presentation} {M : Realization P}
    {s D r a b l d q N : ℕ} {hM : NilSize M s D} (T : SkewQuotient hM r a)
    {ι : Type} {Z U : Finset G} {idx : ↥Z → ι} {g : ι → Fin P.dim → MvPolynomial J ℝ}
    {I : ι → Set G} {φ : M.G ≃* M.G} {side : ↥Z → Bool} {B : ℝ}
    (hc : ∀ i j : ι, ∀ p u m : G,
      FixedGraph e hM b l (dilated e M (g i) (g j)
        (cubeOrigin e p m d) (cubeOrigin e u m d) (p*d) (u*d)) φ q →
      CubeComparison e T.law (vertex M T.π (g i)) (vertex M (T.π ∘ φ) (g j))
        p u m d l D (s*(s*s)) N B)
    (w : (↥Z × ↥U) × (↥Z × ↥U))
    (hw : (side w.1.1 = true ∧ side w.2.1 = false ∧ FixedEdge e hM b l I idx g φ d q w) ∨
      (side w.2.1 = true ∧ side w.1.1 = false ∧ FixedEdge e hM b l I idx g φ d q w.swap)) :
    ∃ m : G, w.1.2.val*m ∈ I (idx w.1.1) ∧ w.2.2.val*m ∈ I (idx w.2.1) ∧
      CubeComparison e T.law (sideVertex T idx g side φ w.1.1) (sideVertex T idx g side φ w.2.1)
        w.1.2.val w.2.2.val m d l D (s*(s*s)) N B := by
  rcases hw with ⟨h₁,h₂,m,h₃,h₄,_,h₅⟩ | ⟨h₁,h₂,m,h₃,h₄,_,h₅⟩
  · refine ⟨m,h₃,h₄,?_⟩
    simp only [sideVertex,h₁,h₂,ite_true,Bool.false_eq_true,ite_false]
    exact hc _ _ _ _ _ h₅
  · refine ⟨m,h₄,h₃,?_⟩
    simp only [sideVertex,h₁,h₂,ite_true,Bool.false_eq_true,ite_false]
    exact (hc _ _ _ _ _ h₅).symm

end SarnakK.PrimeTransfer.MarkGraph
