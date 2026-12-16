module

public import SarnakK.KaiKBoxFree
public import SarnakK.KaiKBoxWeyl

/-!
# Graph codes on all edges with two free labels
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

open Malcev MarkWave MarkWave.Lifting MarkWave.NilPair Hecke

set_option maxHeartbeats 2200000 in
/-- The side is common to the entire graph. For each edge with two
screened labels, factorization yields the graph of an automorphism on a
single arithmetic cube inside both windows. -/
theorem Rich.coded_edge (e : Coordinates K) {s : ℕ} (hc : CentralEstimate e (s*s))
    (r : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ β : ℝ, 0 ≤ β → ∀ᶠ D : ℕ in atTop, ∀ {A : BallSupply K} {k H Q N t q₀ : ℕ}
      {L X c B C : ℝ} {ι : Type} {x : ι → G} {I : ι → Set G}
      {ψ : ι → G → ℂ} {Z : Finset G} {idx : ↥Z → ι}
      {E : Finset ((↥Z × ↥(A.T Q)) × (↥Z × ↥(A.T Q)))}
      {P : Presentation} {M : Realization P} {F : ι → Space P.dim → ℂ}
      {g : ι → Fin P.dim → MvPolynomial (Fin dK) ℝ} {w : Fin P.dim} {u : ℤ}
      (hM : NilSize M s D), freeDegree s ≤ t → freePower r s b ≤ q₀ → P.dim = r → (∀ j, P.chart.Observable P.L (F j)) →
      (∀ j i, (g j i).totalDegree ≤ s) → (∀ i, i ≤ w) → SingleCenter M w →
      (∀ i, Character M w u (F i)) → u ≠ 0 → u.natAbs ≤ D →
      k ≤ D → CutWindows e x I L X H β c k → WindowPeriod ψ D →
      0 < L → 0 < Q → Q ≤ H → SlideGeometry e B N →
      (D:ℝ)^(b+10) ≤ H/(Q:ℝ) → B*((enlargement β*H:ℕ):ℝ) ≤ X/(2*(2*L)) →
      (∀ z, z.val = x (idx z) + centredOffset e (β*H)) →
      Rich Z (A.T Q) E
        (fun z => piece I ψ (fun i n => F i (coords (g i) (rawTime e n))) (idx z))
        (enlargement β*H) Q N (2*L) X B C ((2*D:ℝ)^5)⁻¹ →
      let v := enlargement β*H
      ∃ l : ℕ, D^b ≤ l ∧ (l:ℝ)*D^10 ≤ (v:ℝ)/Q ∧ (v:ℝ)/Q ≤ (D:ℝ)^11*l ∧
      ∀ a ∈ E,
      let i := idx a.1.1
      let j := idx a.2.1
      let p := a.1.2.val
      let q := a.2.2.val
      FreeLabel e M t (D^q₀) (x i) (β*H) (g i) p →
      FreeLabel e M t (D^q₀) (x j) (β*H) (g j) q →
      ∃ (m : G) (d : ℕ), 0 < d ∧ d ≤ D^2 ∧ p*m ∈ I i ∧ q*m ∈ I j ∧
        (∀ t ∈ cube e l, p*(m+d*t) ∈ I i ∧ q*(m+d*t) ∈ I j) ∧
        CodedGraph e hM b l (dilated e M (g i) (g j)
          (cubeOrigin e p m d) (cubeOrigin e q m d) (p*d) (q*d)) := by
  obtain ⟨b,hb,hpair⟩ := Rich.pair_relation e hc r
  refine ⟨b,hb,?_⟩
  intro β hβ
  filter_upwards [hpair, class_ready K r s, FreeLabel.not_bad e r s b β hβ,
    eventually_ge_atTop 2] with D hd hclass hfree hD
  intro A k H Q N t q₀ L X c B C ι x I ψ Z idx E P M F g w u hM ht hq₀ hP
    hF hg hw hs hu hu' hu'' hk W hψ hL hQ hH hgeom hscale hx hz R
  let v := enlargement β*H
  have hHv : H ≤ v := Nat.le_mul_of_pos_left _ (enlargement_pos _)
  have hr : (H:ℝ)/Q ≤ (v:ℝ)/Q :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hHv) (Nat.cast_nonneg _)
  obtain ⟨l,hl,hl',hl''⟩ := cube_side hD (hscale.trans hr)
  refine ⟨l,hl,hl',hl'',?_⟩
  intro a ha i j p q hleft hright
  obtain ⟨m,d,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hd hM hP hF hg hw hu hu' hu'' hk W hψ
    hL hβ hQ hH hgeom hx hz R hl hl' a ha
  refine ⟨m,d,h₁,h₂,h₃,h₄,h₅,?_⟩
  have hcl : ClassReady K P.dim s D := hP.symm ▸ hclass
  have hl₀ : D ≤ l := (Nat.le_self_pow hb.ne' _).trans hl
  rcases h₆.classify hM hcl hb hl hw hs with hbad | hbad | hcode
  · exact (hfree (A := A) hM hP (hg _) ht hq₀ hQ a.1.2.property hl₀
      (hr.trans hl'') h₁ h₂ (W.sites _ _ h₃) hleft hbad).elim
  · exact (hfree (A := A) hM hP (hg _) ht hq₀ hQ a.2.2.property hl₀
      (hr.trans hl'') h₁ h₂ (W.sites _ _ h₄) hright hbad).elim
  · exact hcode

end SarnakK.PrimeTransfer.MarkGraph
