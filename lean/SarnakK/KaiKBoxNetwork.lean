module

public import SarnakK.KaiKBoxSelect

/-!
# Common graph data for the two-step comparison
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

open Malcev MarkWave MarkWave.Lifting MarkWave.NilPair GraphLie SimLift

/-- Only the origin may vary from edge to edge in the affine substitution. -/
def FixedEdge (e : Coordinates K) {P : Presentation} {M : Realization P} {s D : ℕ}
    (hM : NilSize M s D) (b l : ℕ) {ι : Type} {Z T : Finset G}
    (I : ι → Set G) (idx : ↥Z → ι) (g : ι → Fin P.dim → MvPolynomial (Fin dK) ℝ)
    (φ : M.G ≃* M.G) (d q : ℕ) (a : (↥Z × ↥T) × (↥Z × ↥T)) : Prop :=
  let i := idx a.1.1
  let j := idx a.2.1
  let p := a.1.2.val
  let r := a.2.2.val
  ∃ m : G, p*m ∈ I i ∧ r*m ∈ I j ∧
    (∀ t ∈ cube e l, p*(m+d*t) ∈ I i ∧ r*(m+d*t) ∈ I j) ∧
    FixedGraph e hM b l (dilated e M (g i) (g j)
      (cubeOrigin e p m d) (cubeOrigin e r m d) (p*d) (r*d)) φ q

set_option maxHeartbeats 2400000 in
/-- Selection on screened edges gives the same rational automorphism,
step and denominator in one orientation of a bipartite network. -/
theorem Rich.fixed_network (e : Coordinates K) {s : ℕ} (hc : CentralEstimate e (s*s))
    (r : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ β : ℝ, 0 ≤ β → ∀ᶠ D : ℕ in atTop, ∀ {A : BallSupply K} {k H Q N t q₀ : ℕ}
      {L X c B C : ℝ} {ι : Type} {x : ι → G} {I : ι → Set G}
      {ψ : ι → G → ℂ} {Z : Finset G} {idx : ↥Z → ι}
      {E : Finset ((↥Z × ↥(A.T Q)) × (↥Z × ↥(A.T Q)))}
      {P : Presentation} {M : Realization P} {F : ι → Space P.dim → ℂ}
      {g : ι → Fin P.dim → MvPolynomial (Fin dK) ℝ} {w : Fin P.dim} {u : ℤ}
      (hM : NilSize M s D), freeDegree s ≤ t → freePower r s b ≤ q₀ →
      P.dim = r → (∀ j, P.chart.Observable P.L (F j)) →
      (∀ j i, (g j i).totalDegree ≤ s) → (∀ i, i ≤ w) → SingleCenter M w →
      (∀ i, Character M w u (F i)) → u ≠ 0 → u.natAbs ≤ D →
      k ≤ D → CutWindows e x I L X H β c k → WindowPeriod ψ D →
      0 < L → 0 < Q → Q ≤ H → SlideGeometry e B N → 0 < C → 512*C ≤ D →
      (D:ℝ)^(b+10) ≤ H/(Q:ℝ) → B*((enlargement β*H:ℕ):ℝ) ≤ X/(2*(2*L)) →
      (∀ z, z.val = x (idx z) + centredOffset e (β*H)) →
      Rich Z (A.T Q) E
        (fun z => piece I ψ (fun i n => F i (coords (g i) (rawTime e n))) (idx z))
        (enlargement β*H) Q N (2*L) X B C ((2*D:ℝ)^5)⁻¹ →
      Selectable Z (A.T Q) E
        (fun z => piece I ψ (fun i n => F i (coords (g i) (rawTime e n))) (idx z))
        (enlargement β*H) Q N (2*L) X B C ((2*D:ℝ)^5)⁻¹
        (fun a => FreeLabel e M t (D^q₀) (x (idx a.1)) (β*H) (g (idx a.1)) a.2.val) →
      let v := enlargement β*H
      ∃ l : ℕ, D^b ≤ l ∧ (l:ℝ)*D^10 ≤ (v:ℝ)/Q ∧ (v:ℝ)/Q ≤ (D:ℝ)^11*l ∧
      ∃ (z : GraphCode (Fin P.dim) (D^graphPower P.dim b)) (φ : M.G ≃* M.G) (d q : ℕ),
        EffectiveCode hM z φ ∧ 0 < d ∧ d ≤ D^2 ∧ 0 < q ∧ q ≤ D^b ∧
        ∃ side : ↥Z → Bool, ∃ E' ⊆ E, ∃ S η, Network E' S η ∧
          1 ≤ η*(D:ℝ)^(graphColourPower P.dim b + 6) ∧
          ∀ a ∈ E', (side a.1.1 = true ∧ side a.2.1 = false ∧
            FixedEdge e hM b l I idx g φ d q a) ∨
            (side a.2.1 = true ∧ side a.1.1 = false ∧ FixedEdge e hM b l I idx g φ d q a.swap) := by
  obtain ⟨b,hb,hedge⟩ := Rich.coded_edge e hc r
  refine ⟨b,hb,?_⟩
  intro β hβ
  filter_upwards [hedge β hβ, eventually_ge_atTop 3] with D hd hD
  intro A k H Q N t q₀ L X c B C ι x I ψ Z idx E P M F g w u hM ht hq₀ hP
    hF hg hw hs hu hu' hu'' hk W hψ hL hQ hH hgeom hC hC' hscale hx hz R hsel
  obtain ⟨l,hl,hl',hl'',hed⟩ := hd hM ht hq₀ hP hF hg hw hs hu hu' hu'' hk W hψ
    hL hQ hH hgeom hscale hx hz R
  refine ⟨l,hl,hl',hl'',?_⟩
  refine select_graph (clear := fun a => FreeLabel e M t (D^q₀)
    (x (idx a.1)) (β*H) (g (idx a.1)) a.2.val) hM hD hC hC' R hsel (FixedEdge e hM b l I idx g) ?_
  intro a ha hleft hright
  obtain ⟨m,d,hd,hd',hi,hj,ht,hg⟩ := hed a ha hleft hright
  obtain ⟨z,φ,q,hz,hq,hq',hφ⟩ := fixed_with_height hg
  exact ⟨z,φ,d,q,hz,hd,hd',hq,hq',m,hi,hj,ht,hφ⟩

end SarnakK.PrimeTransfer.MarkGraph
