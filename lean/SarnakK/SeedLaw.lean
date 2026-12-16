module

public import SarnakK.SeedIntegrable
public import SarnakK.ConditionalWords
public import SarnakK.LawEntropyTimed

/-!
# Initial dictionary on the actual ordinary law

The sign alphabet is binary almost everywhere, even at fractional sites.
The prediction is only defined up to null sets. No choice of a continuous
representative is needed when compressing a record.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open NumberField Filter MeasureTheory Sampling
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

def seedBit (y : Y) (i : K) : Bool := if timedSign i y = 1 then true else false

theorem measurable_seedBit (i : K) : Measurable (fun y : Y => seedBit y i) :=
  Measurable.ite (measurableSet_eq_fun (timedSign_measurable i) measurable_const)
    measurable_const measurable_const

theorem TimedSamples.seedBit_eq (h : TimedSamples e Ω R l μ) (hR : Tendsto R l atTop) :
    ∀ᵐ y ∂μ, ∀ i : K, (if seedBit y i then (1:ℝ) else -1) = timedSign i y := by
  have hs := ae_all_abs_readSign_eq_one e Ω (μ.map Prod.snd) R hR h.forget
  filter_upwards [ae_of_ae_map (μ := μ) measurable_snd.aemeasurable hs] with y hy
  intro i
  have hi : |timedSign i y| = 1 := hy i
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hi with hi|hi
  · simp [seedBit,hi]
  · norm_num [seedBit,hi]

variable {I T : Type} [Fintype I] [Fintype T] [Nonempty T]
    [MeasurableSpace T] [MeasurableSingletonClass T] {J V : Finset K}

set_option maxHeartbeats 1700000 in
theorem seed_dictionary (hμ : 0 < μ.real Set.univ)
    (r : T → Record J V) (hJ : ∀ s ∈ J, s ≠ 0)
    {θ U S E : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) (hU : 0 < U) (hs : 0 < S) (he : 0 < E)
    (hw : ∀ t, ∀ i ∈ (r t).active, U ≤ (r t).w i)
    (hsize : ∀ t, (r t).eligible.card * θ ≤ S)
    (hE : ∀ t, (∑ i ∈ (r t).active, (r t).ρ i) * ((J.card : ℝ)^2 / (U * θ^J.card)) ≤ E)
    {m : ℕ} (hm : 2 * S ≤ m) (t : Y → T) (ht : Measurable t)
    (a : I → 𝓞 K) (ha : Function.Injective a)
    {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) (W : (𝓞 K ⧸ q) → ℝ)
    (hrows : ∀ᵐ y ∂μ, (r (t y)).matches (fun i => (a i : K))
      (fun i => W (readIdeal e q hq y.2 + Ideal.Quotient.mk q (a i))))
    {δ : ℝ} (hδ : (∫ y, (r (t y)).loss (seedBit y) (fun i => prediction μ i y)
      ∂unitMass μ) ≤ δ) :
    ∃ D : Finset (I → ℝ), D.Nonempty ∧
      Real.log (2 * (D.card : ℝ)) ≤
        Real.log (2 * (Fintype.card T : ℝ)) + m * Real.log ((V.card : ℝ) * 2 + 1) ∧
      (∀ g ∈ D, ∀ x, |g x| ≤ 1) ∧
      ∃ g : Y → I → ℝ, Measurable g ∧ (∀ y, g y ∈ D) ∧
        (∫ y, 𝔼 i, W (readIdeal e q hq y.2 + Ideal.Quotient.mk q (a i)) *
          (prediction μ (a i : K) y - g y i)^2 ∂unitMass μ) ≤ 2 * δ + 4 * E := by
  let _ := unitMass_prob hμ
  have hi : Integrable (fun y => (r (t y)).loss (seedBit y) (fun i => prediction μ i y)) μ :=
    loss_integrable r ht (fun i _ => measurable_seedBit i) (fun y i => prediction μ i y)
      (fun _ => integrable_condExp) (prediction_integrable_sq μ)
  let b (i : I) := (a i : K)
  have hb : Function.Injective b := (IsFractionRing.injective (𝓞 K) K).comp ha
  obtain ⟨D,hn,hc,hbd,v,hv,hd,herr⟩ := initial_dictionary r hJ hθ h1 hU hs he hw hsize hE hm
    t seedBit ht (fun i _ => measurable_seedBit i) (fun y i => prediction μ i y)
    (unitMass_integrable hμ hi)
  refine dictionary_restrict b hn hc hbd v hv hd (fun y i => prediction μ (b i) y)
    (fun y i => W (readIdeal e q hq y.2 + Ideal.Quotient.mk q (a i))) ?_
  refine le_trans (le_of_eq ?_) (herr.trans (add_le_add
    (mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 2)) le_rfl))
  apply integral_congr_ae
  filter_upwards [unitMass_ae hrows] with y hy
  exact ((r (t y)).deviation_rows hb hy (fun i => prediction μ i y) (v y)).symm

end SarnakK.OrdinaryLaw
