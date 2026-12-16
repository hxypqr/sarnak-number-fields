module

public import SarnakK.TraceDilation

/-!
# A fixed source window for the final observation

The enclosing ball is chosen before the prime scale and the prime.
Restricting to the true inverse image can only decrease the error,
since the predictors agree there almost everywhere.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer Frequency Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "dK" => Module.finrank ℚ K
variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem common_source_ball (e : Coordinates K) :
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
    ∀ A : BallSupply K, ball (1 : mixedEmbedding.mixedSpace K) A.r ⊆ G →
    ∀ B : ℝ, ∀ n : ℕ, ∀ p ∈ A.T n,
      (timeMul e p) ⁻¹' closedBall (0 : V) (B * n) ⊆ closedBall (0 : V) (3 * B) := by
  obtain ⟨G,hG,h⟩ := timeMul_balance e
  refine ⟨G,hG,?_⟩
  intro A hA B n p hp x hx
  have hn := ((A.full n p).mp hp).1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : arch K (n : 𝓞 K) = (n : ℝ) • (1 : mixedEmbedding.mixedSpace K) := by
    rw [map_natCast,Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_one]
  have hu : (n : ℝ)⁻¹ • arch K (n : 𝓞 K) ∈ G := by
    rw [he,inv_smul_smul₀ hn'.ne']
    exact mem_of_mem_nhds hG
  have hv := h n hn p n (hA ((A.full n p).mp hp).2.2) hu x
  rw [timeMul_natCast,norm_smul,Real.norm_of_nonneg hn'.le] at hv
  rw [Set.mem_preimage,mem_closedBall,dist_zero_right] at hx
  rw [mem_closedBall,dist_zero_right]
  apply le_of_mul_le_mul_left _ hn'
  linarith only [hv,hx]

theorem sourceSquare_nonneg (e : Coordinates K) (p : 𝓞 K) (ν : Measure Y)
    (F : Y → ℝ) : 0 ≤ sourceSquare e p ν F :=
  integral_nonneg fun _ => sq_nonneg _

theorem sourceSquare_integrable (e : Coordinates K) (p : 𝓞 K) (ν : Measure Y)
    [IsFiniteMeasure ν] (F : Y → ℝ) (hf : Measurable F) (hb : ∀ y, |F y| ≤ 1) :
    Integrable (fun z => (F (timedDilate e p z) - prediction ν 0 z)^2) ν := by
  let _ := timed_borel K
  have hm := hf.comp (continuous_timedDilate e p).measurable
  refine (integrable_const (μ := ν) (4 : ℝ)).mono'
    ((hm.sub (prediction_measurable ν 0)).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [prediction_bound ν 0] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h₁ : |F (timedDilate e p z) - prediction ν 0 z| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [hb (timedDilate e p z),hz])
  simpa only [sq_abs,show (2:ℝ)^2 = 4 by norm_num] using
    pow_le_pow_left₀ (abs_nonneg _) h₁ 2

theorem TimedSamples.sourceSquare_mono (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΨ : Bornology.IsBounded Ψ) (hs : Ω ⊆ Ψ) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν)
    (p : 𝓞 K) (F : Y → ℝ) (hf : Measurable F) (hF : ∀ y, |F y| ≤ 1) :
    sourceSquare e p μ F ≤ sourceSquare e p ν F := by
  have hle : μ ≤ ν := by
    rw [← h.restrict hΨ hs hb hR hν]
    exact Measure.restrict_le_self
  refine le_trans ?_ (integral_mono_measure hle
    (Eventually.of_forall fun _ => sq_nonneg _) (sourceSquare_integrable e p ν F hf hF))
  apply le_of_eq
  refine integral_congr_ae ?_
  filter_upwards [h.predict_restrict hΨ hs hb hR hν 0] with y hy
  rw [hy]

end SarnakK.OrdinaryLaw
