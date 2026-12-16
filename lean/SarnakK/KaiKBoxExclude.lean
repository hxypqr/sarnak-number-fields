module

public import SarnakK.KaiKBoxFirst
public import SarnakK.RealizeKPairExclusion

/-!
# A smaller-rank skew stage without a short row relation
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

set_option maxHeartbeats 3400000 in
/-- The graph loss b is chosen before the exponent u₀ required from the
two-step estimate. A short row relation on this output would already
contradict the original horizontal exclusions. -/
theorem Rich.excluded_network (e : Coordinates K) {s : ℕ} (hc : CentralEstimate e (s*s))
    (r : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ u₀ : ℕ, ∀ {a₀ b₀ : ℕ}, 0 < a₀ → 1 < b₀ → ∀ B J₀ : ℕ,
    ∀ {L β R C : ℝ}, 0 < L → 0 ≤ β → 0 < C →
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D : ℕ}, MarkedWindow a₀ b₀ B J₀ i u H X →
    i+1 ≤ D → D^(b+10) ≤ 2^i →
    ∀ {A : BallSupply K} {k N t q₀ : ℕ} {c : ℝ} {ι : Type}
      {x : ι → G} {I : ι → Set G} {ψ : ι → G → ℂ} {Z : Finset G} {idx : ↥Z → ι}
      {E : Arcs Z (A.T (2^u))} {P : Presentation} {M : Realization P}
      {F : ι → Space P.dim → ℂ} {g : ι → Fin P.dim → MvPolynomial J ℝ}
      {w : Fin P.dim} {o : ℤ} (_hM : NilSize M s D),
      exclusionDegree s ≤ t → freePower r s b ≤ q₀ →
      exclusionPower r s (FirstBreak.price r) b u₀ ≤ q₀ → P.dim = r →
      (∀ j, P.chart.Observable P.L (F j)) → (∀ j i, (g j i).totalDegree ≤ s) →
      (∀ j, ∀ u : HorizontalForm M t (D^q₀), ∀ d : ℕ, 0 < d → d ≤ D^q₀ →
        ¬ Horizontal.Relation t (fun y => u.value (M.law.coord.symm (coords (g j) y)))
          (Metric.closedBall (rawTime e (x j)) (β*H)) d (D^q₀:ℕ)) →
      (∀ i, i ≤ w) → SingleCenter M w →
      (∀ i, Character M w o (F i)) → o ≠ 0 → o.natAbs ≤ D →
      k ≤ D → CutWindows e x I L X H β c k → WindowPeriod ψ D → SlideGeometry e R N →
      (∀ z, z.val = x (idx z) + centredOffset e (β*H)) →
      Rich Z (A.T (2^u)) E
        (fun z => piece I ψ (fun i n => F i (coords (g i) (rawTime e n))) (idx z))
        (enlargement β*H) (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹ →
      Selectable Z (A.T (2^u)) E
        (fun z => piece I ψ (fun i n => F i (coords (g i) (rawTime e n))) (idx z))
        (enlargement β*H) (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹
        (fun a => FreeLabel e M t (D^q₀) (x (idx a.1)) (β*H) (g (idx a.1)) a.2.val) →
      ¬ (∀ x y : M.G, Commute x y) →
      let p := startPower dK r s b
      ∃ r' < r, ∃ W : Stage e r',
        W.law.B ≠ 0 ∧ W.law.scale ≤ (D:ℝ)^p ∧
        W.h = (enlargement β*H:ℕ) ∧ W.d = s*(s*s) ∧ W.M = 1 ∧
        ∃ E' ⊆ E, ∃ S η, Network E' S η ∧
          1 ≤ η*(D:ℝ)^p ∧ Ends E' (fun y => y.val ∈ S) ∧
          ∃ (N' : ℕ) (T₀ : ℝ), 0 < N' ∧ N' ≤ D^p ∧ 1 ≤ T₀ ∧ T₀ ≤ (D:ℝ)^p ∧
            RawBook W E' W.d N' T₀ ∧ (∃ z₀ H₀, Model W S z₀ H₀) ∧
            ∀ m : ℕ, 0 < m → m ≤ D^u₀ → ¬ RowRelation W S m ((D:ℝ)^u₀) := by
  obtain ⟨b,hb,h⟩ := Rich.first_network e hc r
  refine ⟨b,hb,?_⟩
  intro u₀ a₀ b₀ ha₀ hb₀ B J₀ L β R C hL hβ hC
  filter_upwards [h (R := R) ha₀ hb₀ B J₀ hL hβ hC] with X hX
  intro i u H D hwin hi hscale A k N t q₀ c ι x I ψ Z idx E P M F g w o hM
    ht hq₀ he₀ hP hF hg hexc hw hs ho ho' ho'' hk W hψ hgeom hz hrich hsel hnon
  subst r
  have ht' : freeDegree s ≤ t := by
    unfold exclusionDegree at ht
    unfold freeDegree
    omega
  obtain ⟨r',hr',T,z,φ,side,U,hready,hcode,_,hB,hprice,hh,hdeg,hinit,hsite,
    E',hE,S,η,hn,hη,hends,N',T₀,hN,hN',hT,hT',hraw,hmodel⟩ :=
    hX (A := A) (t := t) (q₀ := q₀) hwin hi hscale hM ht' hq₀ rfl hF hg hw hs
      ho ho' ho'' hk W hψ hgeom hz hrich hsel hnon
  refine ⟨r',hr',U,hB,hprice,hh,hdeg,hinit,E',hE,S,η,hn,hη,hends,N',T₀,
    hN,hN',hT,hT',hraw,hmodel,?_⟩
  intro m hm hm'
  exact no_rows e T hready (hr'.le.trans hready.basic.ready.dim) hβ ht he₀
    hcode.1 hz hh hdeg hsite hn.subset hexc hm hm'

end SarnakK.PrimeTransfer.MarkGraph
