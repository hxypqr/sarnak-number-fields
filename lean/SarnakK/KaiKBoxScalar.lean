module

public import SarnakK.KaiKBoxPhase
public import SarnakK.PhaseKScalarBook

/-!
# A common integral approximation on both windows of a rich abelian edge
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

open Malcev MarkWave ArchPeriod Hecke

set_option maxHeartbeats 2200000 in
/-- For an abelian single-centre packet, the quantitative Weyl estimate on
ordinary cubes gives a simultaneous scalar comparison on both windows.
Only the denominator and polynomial may depend on the edge. -/
theorem Rich.scalar_edge (e : Coordinates K) {s : ℕ} (hw : CubeWeyl e s) :
    ∃ u p : ℕ, ∀ᶠ D : ℕ in atTop,
    ∀ {A : BallSupply K} {k H Q N : ℕ} {L X β c B C : ℝ}
      {ι : Type} {x : ι → G} {I : ι → Set G} {ψ : ι → G → ℂ}
      {Z : Finset G} {idx : ↥Z → ι} {E : SimLift.Arcs Z (A.T Q)}
      {P : Presentation} {M : Realization P} {F : ι → Space P.dim → ℂ}
      {g : ι → Fin P.dim → MvPolynomial J ℝ} {w : Fin P.dim} {o : ℤ},
      NilSize M s D → (∀ j, P.chart.Observable P.L (F j)) →
      (∀ j i, (g j i).totalDegree ≤ s) → (∀ i, i ≤ w) → SingleCenter M w →
      (∀ x y : M.G, Commute x y) → (∀ i, NilPair.Character M w o (F i)) →
      k ≤ D → CutWindows e x I L X H β c k → WindowPeriod ψ D →
      0 < L → 0 ≤ β → 0 < Q → Q ≤ H → SlideGeometry e B N →
      (D:ℝ)^u ≤ H/(Q:ℝ) → B*((enlargement β*H:ℕ):ℝ) ≤ X/(2*(2*L)) →
      (∀ z, z.val = x (idx z) + centredOffset e (β*H)) →
      Rich Z (A.T Q) E
        (fun z => piece I ψ (fun i n => F i (coords (g i) (rawTime e n))) (idx z))
        (enlargement β*H) Q N (2*L) X B C ((2*D:ℝ)^5)⁻¹ →
      ∀ a ∈ E, ∃ q : ℕ, SimLift.ScalarEdge e
        (fun z => MvPolynomial.C (o:ℝ) * g (idx z) w)
        (enlargement β*H:ℕ) s D p q a := by
  obtain ⟨b,p,hb,h⟩ := CubeWeyl.restore e hw 11
  refine ⟨b+10,p,?_⟩
  filter_upwards [h, Rich.cube_mean e, comparison_radius e 11 1 zero_le_one,
    eventually_ge_atTop 2] with D hweyl hcube hr hD
  intro A k H Q N L X β c B C ι x I ψ Z idx E P M F g w o
    hM hF hg hw' hc hab ho hk W hψ hL hβ hQ hH hgeom hs hx hz R a ha
  let v := enlargement β*H
  have hHv : H ≤ v := Nat.le_mul_of_pos_left _ (enlargement_pos _)
  have hs' : (D:ℝ)^(b+10) ≤ (v:ℝ)/Q := hs.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hHv) (Nat.cast_nonneg _))
  obtain ⟨l,hl,hl',hl''⟩ := cube_side hD hs'
  have hl₀ : 0 < l := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hl
  obtain ⟨m,d,h₁,h₂,h₃,h₄,_,h₆⟩ := hcube (f := fun i n => F i (coords (g i) (rawTime e n)))
    hk W hψ (fun i _ => (hF i).unit _) hL hβ hQ hH hgeom hx hz R hl₀ hl' a ha
  have hdim := circle_dimension hM hw' hc hab
  have hmean := h₆.trans_le (edgePoly_mean e _ _ m d l hM hdim (hF _) (hF _) (ho _) (ho _) _ _)
  obtain ⟨q,hq,hq',U,hU,happrox⟩ := hweyl
    (edgePoly_degree e _ _ o (hg _ w) (hg _ w)) hl h₁ h₂ hmean
  refine ⟨q,hq,hq',U,hU,?_⟩
  have hball (z : ↥Z) (r : ↥(A.T Q)) (hm : r.val*m ∈ I (idx z)) (t : V)
      (ht : ‖timeMul e r.val t - rawTime e z.val‖ ≤ (v:ℝ)) :
      ‖t-rawTime e m‖ ≤ (D:ℝ)^(11+1)*l := by
    refine hr (A := A) (p := r.val) (x := rawTime e z.val) hQ r.property hl'' ?_ ?_
    · rw [timeMul_raw,← map_sub,hz,one_mul]
      exact cube_raw e (offset_cube e hβ (hQ.trans_le hH) (W.sites _ _ hm))
    · rwa [one_mul]
  intro t ht
  have hu := happrox t (ht.elim (hball _ _ h₃ t) (hball _ _ h₄ t))
  rw [edgePoly_eval] at hu
  exact hu

end SarnakK.PrimeTransfer.MarkGraph
