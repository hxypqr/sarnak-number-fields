module

public import SarnakK.KaiKBoxReady
public import SarnakK.RealizeKPairComparison
public import SarnakK.PhaseKCubeRoom

/-!
# Uniform two-step comparison networks on the marked scales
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
/-- The degree, screening costs and edge-density loss are chosen before
the marked scale. The quotient may be chosen after the packet and with any
fixed polynomial growth exponent. The same stage works on both orientations. -/
theorem Rich.stage_network (e : Coordinates K) {s : ℕ} (hc : CentralEstimate e (s*s))
    (r : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ {a₀ b₀ : ℕ}, 0 < a₀ → 1 < b₀ → ∀ B J₀ : ℕ,
    ∀ {L β R C : ℝ}, 0 < L → 0 ≤ β → 0 < C →
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D : ℕ}, MarkedWindow a₀ b₀ B J₀ i u H X →
    i+1 ≤ D → D^(b+10) ≤ 2^i →
    ∀ {A : BallSupply K} {k N t q₀ : ℕ} {c : ℝ} {ι : Type}
      {x : ι → G} {I : ι → Set G} {ψ : ι → G → ℂ} {Z : Finset G} {idx : ↥Z → ι}
      {E : Arcs Z (A.T (2^u))} {P : Presentation} {M : Realization P}
      {F : ι → Space P.dim → ℂ} {g : ι → Fin P.dim → MvPolynomial J ℝ}
      {w : Fin P.dim} {o : ℤ} (hM : NilSize M s D),
      freeDegree s ≤ t → freePower r s b ≤ q₀ → P.dim = r →
      (∀ j, P.chart.Observable P.L (F j)) → (∀ j i, (g j i).totalDegree ≤ s) →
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
      ∀ {r' a : ℕ} (T : SkewQuotient hM r' (D^a)),
      ∃ (z : GraphCode (Fin P.dim) (D^graphPower P.dim b))
        (φ : M.G ≃* M.G) (side : ↥Z → Bool) (W : Stage e r'),
        EffectiveCode hM z φ ∧ W.law = T.law ∧ W.h = (enlargement β*H:ℕ) ∧
        W.d = s*(s*s) ∧ W.M = 1 ∧ (∀ y : ↥Z, W.g y.val = sideVertex T idx g side φ y) ∧
        ∃ E' ⊆ E, ∃ S η, Network E' S η ∧
          1 ≤ η*(D:ℝ)^(graphColourPower P.dim b + 6) ∧ Ends E' (fun y => y.val ∈ S) ∧
          ∃ N' : ℕ, 0 < N' ∧ N' ≤ D^bookPower P.dim s b ∧
            RawBook W E' W.d N' ((D:ℝ)^comparisonPower dK P.dim s a b) ∧
            ∃ z₀ H₀, Model W S z₀ H₀ := by
  obtain ⟨b,hb,h⟩ := Rich.fixed_network e hc r
  refine ⟨b,hb,?_⟩
  intro a₀ b₀ ha₀ hb₀ B J₀ L β R C hL hβ hC
  have hready := (h β hβ).and ((compare_ready K r s).and ((book_of_fixed e).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (512*C)))))
  have hroom := cube_room ha₀ hb₀ B J₀ (enlargement β) (enlargement_pos β)
    (b+10) hL R _ hready
  filter_upwards [hroom] with X hX
  intro i u H D hwin hD hscale A k N t q₀ c ι x I ψ Z idx E P M F g w o hM
    ht hq₀ hP hF hg hw hs ho ho' ho'' hk W hψ hgeom hz hrich hsel r' a T
  obtain ⟨⟨hnet,h₁,hbook,hC'⟩,hH,hQ,hx⟩ := hX hwin hD hscale
  have h₂ : 0 < 2^u := by positivity
  have h₃ : CompareReady K P.dim s D := hP.symm ▸ h₁
  obtain ⟨l,hl,_,hl',z,φ,d,q,hφ,hd,hd',hq,hq',side,E₀,hE₀,S,η,hn,hη,hed⟩ :=
    hnet (A := A) (t := t) (q₀ := q₀) hM ht hq₀ hP hF hg hw hs ho ho' ho'' hk W hψ
      hL h₂ hH hgeom hC hC' hQ hx hz hrich hsel
  obtain ⟨U,hU,hv,hdeg,hinit,hsite,E',hE',hgraph,hends,hdata⟩ :=
    hbook (A := A) (B := (D:ℝ)^comparisonPower dK P.dim s a b) T h₃ (by omega)
      hφ.1 hg hβ h₂ hH W hz hl hl' hd hd' hq hq' hn hed
      (fun i j _ _ _ hf => hf.compare T h₃ hb hl hφ.1 (hg i) (hg j))
  exact ⟨z,φ,side,U,hφ,hU,hv,hdeg,hinit,hsite,E',hE'.trans hE₀,S,η,hgraph,hη,hends,hdata⟩

end SarnakK.PrimeTransfer.MarkGraph
