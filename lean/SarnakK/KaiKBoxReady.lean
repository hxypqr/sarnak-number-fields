module

public import SarnakK.KaiKBoxStage
public import SarnakK.RealizeKPairIncrements

/-!
# A comparison book with a single denominator on the selected network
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
open ArchPeriod Hecke MixedCentral Flatten

def bookPower (r s b : ℕ) := 2*(s*(s*s)) + denPower s (graphPower r b) b

set_option maxHeartbeats 2400000 in
/-- Project the directed graph identities, orient the vertex family once
and restrict to the network support. The common dilation stays polynomial
in D independently of the ambient positions and the selected side. -/
theorem book_of_fixed (e : Coordinates K) :
    ∀ᶠ D : ℕ in atTop, ∀ {A : BallSupply K} {P : Presentation} {M : Realization P}
      {s r a b l d q Q H k : ℕ} {hM : NilSize M s D} (T : SkewQuotient hM r (D^a))
      {L X β c B η : ℝ} {ι : Type} {x : ι → G} {I : ι → Set G}
      {Z S : Finset G} {E : Arcs Z (A.T Q)} {idx : ↥Z → ι}
      {g : ι → Fin P.dim → MvPolynomial J ℝ} {side : ↥Z → Bool}
      {φ : M.G ≃* M.G} {z : GraphCode (Fin P.dim) (D^graphPower P.dim b)},
      CompareReady K P.dim s D → 1 ≤ D → Implements hM φ (decode z) →
      (∀ i j, (g i j).totalDegree ≤ s) →
      0 ≤ β → 0 < Q → Q ≤ H → CutWindows e x I L X H β c k →
      (∀ y, y.val = x (idx y) + centredOffset e (β*H)) →
      D^b ≤ l → ((enlargement β*H:ℕ):ℝ)/Q ≤ (D:ℝ)^11*l →
      0 < d → d ≤ D^2 → 0 < q → q ≤ D^b →
      Network E S η → (∀ w ∈ E, (side w.1.1 = true ∧ side w.2.1 = false ∧
        FixedEdge e hM b l I idx g φ d q w) ∨ (side w.2.1 = true ∧ side w.1.1 = false ∧
          FixedEdge e hM b l I idx g φ d q w.swap)) →
      (∀ i j : ι, ∀ p u m : G,
        FixedGraph e hM b l (dilated e M (g i) (g j)
          (cubeOrigin e p m d) (cubeOrigin e u m d) (p*d) (u*d)) φ q →
        CubeComparison e T.law (vertex M T.π (g i)) (vertex M (T.π ∘ φ) (g j))
          p u m d l D (s*(s*s)) (compareDen dK P.dim s (codeDen z) q) B) →
      ∃ W : Stage e r, W.law = T.law ∧ W.h = (enlargement β*H:ℕ) ∧ W.d = s*(s*s) ∧
        W.M = 1 ∧ (∀ y : ↥Z, W.g y.val = sideVertex T idx g side φ y) ∧
        ∃ E' ⊆ E, Network E' S η ∧ Ends E' (fun y => y.val ∈ S) ∧
          ∃ N : ℕ, 0 < N ∧ N ≤ D^bookPower P.dim s b ∧ RawBook W E' W.d N B ∧
            ∃ P₀ H₀, Model W S P₀ H₀ := by
  filter_upwards [raw_book_of_cubes e] with D h
  intro A P M s r a b l d q Q H k hM T L X β c B η ι x I Z S E idx g side φ z
    hready hD hi hg hβ hQ hH hw hz hl hl' hd hd' hq hq' hnet hedge hcomp
  let v := enlargement β*H
  let N := compareDen dK P.dim s (codeDen z) q
  have hN : 0 < N := compareDen_pos _ _ _ (codeDen_pos _) hq
  have hN' : d^(s*(s*s))*N ≤ D^bookPower P.dim s b := by
    have hh : N ≤ D^denPower s (graphPower P.dim b) b :=
      compareDen_le hready.basic.den hready.fixed hready.sample
        (codeDen_le z (Nat.one_le_pow _ _ hD)) hq'
    rw [bookPower,pow_add,pow_mul D 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hd' _) hh
  have hH₀ := hQ.trans_le hH
  have hv : 0 < v := Nat.mul_pos (enlargement_pos _) hH₀
  have hl₀ : 0 < l := lt_of_lt_of_le (Nat.pow_pos hD) hl
  let f := sideVertex T idx g side φ
  have hraw : RawBook (vertexStage e T.law (s*(s*s)) v hv f) E (s*(s*s))
      (d^(s*(s*s))*N) B := by
    refine h (A := A) hv hQ hd hl₀ hl' ?_
    intro w hmem
    obtain ⟨m,hm,_,hcmp⟩ := orient_fixed T hcomp w (hedge w hmem)
    refine ⟨m,?_,hcmp⟩
    rw [hz]
    exact offset_cube e hβ hH₀ (hw.sites _ _ hm)
  have hpoly (y : ↥Z) : PolyPair (s*(s*s)) (f y) :=
    sideVertex_poly e T hi hD hready.basic.ready.dim hg side y
  obtain ⟨E',hE',hn,hend,hb,hmodel⟩ := raw_restrict hnet hpoly hraw
  exact ⟨_,rfl,rfl,rfl,rfl,vertexStage_site e T.law (s*(s*s)) v hv f,
    E',hE',hn,hend,_,by positivity,hN',hb,hmodel⟩

end SarnakK.PrimeTransfer.MarkGraph
