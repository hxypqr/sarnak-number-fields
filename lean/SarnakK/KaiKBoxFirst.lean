module

public import SarnakK.KaiKBoxScale
public import SarnakK.SkewKQuotient

/-!
# A common polynomial cost for the first noncommutative quotient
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

/-- One exponent pays for the two-step law, loss of graph density,
integral dilation, and restored comparison error. -/
def startPower (n r s b : ℕ) :=
  max (max (FirstBreak.price r) (graphColourPower r b + 6))
    (max (bookPower r s b) (comparisonPower n r s (FirstBreak.price r) b))

set_option maxHeartbeats 3400000 in
/-- A noncommutative packet gives a skew stage of strictly smaller rank.
The costs are fixed in terms of the degree, rank and factorization loss
before the model, network or windows are chosen. -/
theorem Rich.first_network (e : Coordinates K) {s : ℕ} (hc : CentralEstimate e (s*s))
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
      ¬ (∀ x y : M.G, Commute x y) →
      let p := startPower dK r s b
      ∃ r' < r, ∃ (T : SkewQuotient hM r' (D^FirstBreak.price r))
        (z : GraphCode (Fin P.dim) (D^graphPower r b))
        (φ : M.G ≃* M.G) (side : ↥Z → Bool) (W : Stage e r'),
        CompareReady K r s D ∧ EffectiveCode hM z φ ∧ W.law = T.law ∧
        W.law.B ≠ 0 ∧ W.law.scale ≤ (D:ℝ)^p ∧
        W.h = (enlargement β*H:ℕ) ∧ W.d = s*(s*s) ∧ W.M = 1 ∧
        (∀ y : ↥Z, W.g y.val = sideVertex T idx g side φ y) ∧
        ∃ E' ⊆ E, ∃ S η, Network E' S η ∧
          1 ≤ η*(D:ℝ)^p ∧ Ends E' (fun y => y.val ∈ S) ∧
          ∃ (N' : ℕ) (T₀ : ℝ), 0 < N' ∧ N' ≤ D^p ∧ 1 ≤ T₀ ∧ T₀ ≤ (D:ℝ)^p ∧
            RawBook W E' W.d N' T₀ ∧ ∃ z₀ H₀, Model W S z₀ H₀ := by
  obtain ⟨b,hb,h⟩ := Rich.stage_network e hc r
  refine ⟨b,hb,?_⟩
  intro a₀ b₀ ha₀ hb₀ B J₀ L β R C hL hβ hC
  have hready := eventually_indices ha₀ hb₀ B J₀ (eventually_ge_atTop 0)
    (eventually_ge_atTop 0) (compare_ready K r s)
  filter_upwards [h (R := R) ha₀ hb₀ B J₀ hL hβ hC, hready] with X hX hD
  intro i u H D hwin hi hscale A k N t q₀ c ι x I ψ Z idx E P M F g w o hM
    ht hq₀ hP hF hg hw hs ho ho' ho'' hk W hψ hgeom hz hrich hsel hnon
  subst r
  have hd := (hD hwin D hi).2.2
  have hD₀ : 1 ≤ D := by omega
  have hD₁ : (1:ℝ) ≤ D := Nat.one_le_cast.mpr hD₀
  obtain ⟨r',hr',⟨T⟩⟩ := FirstBreak.exists_quotient hM hd.basic.ready.dim hd.basic.ready.two hnon
  obtain ⟨z,φ,side,U,hφ,hlaw,hh,hdeg,hinit,hsite,E',hE,S,η,hn,hη,hends,
      N',hN,hN',hraw,hmodel⟩ :=
    hX (A := A) (t := t) (q₀ := q₀) hwin hi hscale hM ht hq₀ rfl hF hg hw hs ho ho' ho''
      hk W hψ hgeom hz hrich hsel T
  refine ⟨r',hr',T,z,φ,side,U,hd,hφ,hlaw,hlaw.symm ▸ T.nonzero,?_,
    hh,hdeg,hinit,hsite,E',hE,S,η,hn,?_,hends,N',_,hN,?_,one_le_pow₀ hD₁,?_,hraw,hmodel⟩
  · rw [hlaw]
    have hbound := T.scale
    rw [Nat.cast_pow] at hbound
    exact hbound.trans (pow_le_pow_right₀ hD₁ (by unfold startPower; omega))
  · exact hη.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hD₁ (by unfold startPower; omega)) hn.pos.le)
  · exact hN'.trans (Nat.pow_le_pow_right hD₀ (by unfold startPower; omega))
  · exact pow_le_pow_right₀ hD₁ (by unfold startPower; omega)

end SarnakK.PrimeTransfer.MarkGraph
