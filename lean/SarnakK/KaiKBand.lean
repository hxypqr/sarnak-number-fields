module

public import SarnakK.SignBridgeEndpoint
public import SarnakK.KaiKRegionBasis

/-!
# Recovery of all windows from one coordinate system

A single basis suffices in both the sign estimate and the prime
cube estimates. Only after recovery do we transport the ordinary
correlations to a different basis.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw
open WeightedDescent.Harmonic
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}
    {e : Coordinates K}

theorem BandData.centre (h : BandData e W) (hw : BoundedWaves W)
    (hm : MitsuiBalls K) (A : BallSupply K) (r : ℕ) {B : ℝ} (hb : 0 < B) :
    CentreBound e A (pulledTests e W r) B := by
  obtain ⟨S,hS,model,apx,hdec⟩ := h r
  have hs : realParts (sourceWaves K (W r)) ⊆ realParts S := by
    rintro g ⟨f,hf,he⟩
    exact ⟨f,hS hf,he⟩
  exact cut_centre (real_cut_model model (hS sourceWaves_one)) (realParts_real S)
    apx.real hm A hb hs (hw.pulled e r) (real_cut_decay model hdec)

/-- The ultrafilter argument needs only the band data in the basis
of the chosen region. -/
theorem BandData.ordinary (h : BandData e W) (hw : BoundedWaves W)
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r) (hm : MitsuiBalls K)
    (hv : ∀ m, 2 ≤ m → CentredCounts e m) : OrdinaryChowla e := by
  apply (ordinary_iff_even e).mpr
  intro Ω hΩ hb s hne he
  change Tendsto (evenAverage e Ω s) atTop (𝓝 0)
  have hs : 2 ≤ s.card := by
    have hp := Finset.card_pos.mpr hne
    obtain ⟨m,hme⟩ := he
    omega
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hbad
  have hx (n : ℕ) : ∃ r : ℝ, (n : ℝ) ≤ r ∧ ε ≤ dist (evenAverage e Ω s r) 0 := by
    by_contra! hsmall
    exact hbad ((eventually_ge_atTop (n : ℝ)).mono fun r hr => hsmall r hr)
  choose R hR hfail using hx
  have ht : Tendsto R atTop atTop := tendsto_atTop_mono hR tendsto_natCast_atTop_atTop
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hr := ht.mono_left hu
  obtain ⟨μ,hμ,_⟩ := timed_limit e Ω hΩ R U hr
  have ha := hm.origin e Ω hΩ hb R ht U hu μ hμ
  obtain ⟨G,hG,hfit⟩ := ((prefix_recovery K).source.sliding hm).traces e Ω hΩ hb R ht U hu
  obtain ⟨A,hA,⟨L⟩⟩ := upper_box hm e Ω hΩ R U hr hG
  have hex (p) : FieldExterior (L.law p : Measure (TimedOrbit K)) :=
    (L.samples p).field_exterior Metric.isBounded_closedBall
      ((convex_closedBall _ _).addHaar_frontier volume) ht hu hm.windows
  obtain ⟨j,hj⟩ := hne
  obtain ⟨M,hM,hcov⟩ := observation_box e A s j
  obtain ⟨Z⟩ := hfit A hA L hex M hM
  let P := finiteSignEnvelope hw L hr (fun r => h.centre hw hm A r L.pos)
  let O := (Z.estimates P hr (zero_le_one.trans hM) hex).observation s j hr hj hcov
  have hn := hμ.moment hΩ hb hr ha s
  rw [O.cancel hμ hΩ hb hr hi (hv _ hs) hs he] at hn
  obtain ⟨n,hn'⟩ := (Metric.tendsto_nhds.mp hn ε hε).exists
  exact (hfail n).not_gt hn'

theorem both_of_one_band
    (hi : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse W t)
    (hm : MitsuiBalls K) (hv : ∀ m, 2 ≤ m → CentredCounts e m)
    (h : Hypothesis K → BandData e (unitWaves W)) :
    Theorem12 K ∧ Theorem11 K := by
  have hc := (theorem12_one_basis e).mpr fun hK =>
    (h hK).ordinary unitWaves_bounded
      (fun r hr => unitWaves_inverse (inverse_of_cofinal hi r hr)) hm hv
  exact ⟨hc,theorem11_of_theorem12 hc⟩

end SarnakK.Hecke
