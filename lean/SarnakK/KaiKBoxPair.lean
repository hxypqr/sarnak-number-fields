module

public import SarnakK.KaiKBoxRich
public import SarnakK.RealizeKPairEdge

/-!
# A bounded-height relation on a cube inside every rich edge
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

open MarkWave Malcev MarkWave.Lifting MarkWave.NilPair

/-- Origin for positive-coordinate orbit parametrizations of a zero-based
dilated subcube. -/
def cubeOrigin (e : Coordinates K) (p m : G) (d : ℕ) := p*(m-d*firstPoint e)

theorem site_cubeOrigin (e : Coordinates K) (p m t : G) (d : ℕ) :
    Lifting.site (cubeOrigin e p m d) (p*d) (firstPoint e + t) = p*(m+d*t) := by
  unfold cubeOrigin Lifting.site
  ring

set_option maxHeartbeats 1800000 in
/-- Apply quantitative nilsequence factorization directly to the prime
overlap graph. The same exponent and side work for every retained edge. -/
theorem Rich.pair_relation (e : Coordinates K) {s : ℕ} (hc : CentralEstimate e (s*s))
    (r : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ D : ℕ in atTop, ∀ {A : BallSupply K} {k H Q N l : ℕ}
      {L X β c B C : ℝ} {ι : Type} {x : ι → G} {I : ι → Set G}
      {ψ : ι → G → ℂ} {Z : Finset G} {idx : ↥Z → ι}
      {E : Finset ((↥Z × ↥(A.T Q)) × (↥Z × ↥(A.T Q)))}
      {P : Presentation} {M : Realization P} {F : ι → Space P.dim → ℂ}
      {g : ι → Fin P.dim → MvPolynomial (Fin dK) ℝ} {w : Fin P.dim} {u : ℤ},
      NilSize M s D → P.dim = r → (∀ j, P.chart.Observable P.L (F j)) →
      (∀ j i, (g j i).totalDegree ≤ s) → (∀ i, i ≤ w) →
      (∀ i, Character M w u (F i)) → u ≠ 0 → u.natAbs ≤ D →
      k ≤ D → CutWindows e x I L X H β c k → WindowPeriod ψ D →
      0 < L → 0 ≤ β → 0 < Q → Q ≤ H → SlideGeometry e B N →
      B*((enlargement β*H:ℕ):ℝ) ≤ X/(2*(2*L)) →
      (∀ z, z.val = x (idx z) + centredOffset e (β*H)) →
      Rich Z (A.T Q) E
        (fun z => piece I ψ (fun i n => F i (coords (g i) (rawTime e n))) (idx z))
        (enlargement β*H) Q N (2*L) X B C ((2*D:ℝ)^5)⁻¹ →
      D^b ≤ l → (l:ℝ)*D^10 ≤ ((enlargement β*H:ℕ):ℝ)/Q →
      ∀ a ∈ E,
      let i := idx a.1.1
      let j := idx a.2.1
      let p := a.1.2.val
      let q := a.2.2.val
      ∃ (m : G) (d : ℕ), 0 < d ∧ d ≤ D^2 ∧ p*m ∈ I i ∧ q*m ∈ I j ∧
        (∀ t ∈ cube e l, p*(m+d*t) ∈ I i ∧ q*(m+d*t) ∈ I j) ∧
        Relation e M w s l (D^b) (dilated e M (g i) (g j)
          (cubeOrigin e p m d) (cubeOrigin e q m d) (p*d) (q*d)) := by
  obtain ⟨b,hb,hpair⟩ := dilated_estimate hc r 10
  refine ⟨b,hb,?_⟩
  filter_upwards [hpair, Rich.cube_mean e, eventually_gt_atTop 0] with D hd hcube hD
  intro A k H Q N l L X β c B C ι x I ψ Z idx E P M F g w u
    hM hP hF hg hw hu hu' hu'' hk W hψ hL hβ hQ hH hgeom hx hz R hl hl' a ha
  have hl₀ : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨m,d,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hcube (f := fun i n => F i (coords (g i) (rawTime e n)))
    hk W hψ (fun i _ => (hF i).unit _) hL hβ hQ hH hgeom hx hz R hl₀ hl' a ha
  refine ⟨m,d,h₁,h₂,h₃,h₄,h₅,?_⟩
  apply hd l hl hM hP (hF _) (hF _) w hw (hu _) hu' hu'' _ _ (hg _) (hg _)
  simp only [site_cubeOrigin]
  exact h₆.le

end SarnakK.PrimeTransfer.MarkGraph
