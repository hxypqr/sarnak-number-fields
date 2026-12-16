module

public import SarnakK.SeedOffsets
public import SarnakK.SeedParameters

/-!
# Dictionary with the original cut weight and actual product divisors

The common-window fitting error is multiplied by the ratio of the
maximal norm to the upper volume. In particular no reciprocal of the
small product mass is lost in transferring the predictor.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Seed
open Filter MeasureTheory NumberField OrdinaryLaw
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E]
    {e : Coordinates K} {Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {ν : Measure (TimedOrbit K)} [IsFiniteMeasure ν]
    {n : ℕ} {J : Finset K}

theorem transfer_factor (A : SeedFamily K) (W : EntropyWindow e R U)
    {B : ℕ} (hB : ∀ d ∈ A.P, Ideal.absNorm (Ideal.span {d}) ≤ B) :
    (A.P.card : ℝ) / (W.law.real Set.univ * A.mass) ≤ B / W.law.real Set.univ := by
  have h (d : 𝓞 K) (hd : d ∈ A.P) : 1 ≤ (B:ℝ) * invNorm d := by
    have hp : 0 < (Ideal.absNorm (Ideal.span {d}) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp (A.nonzero _ hd))))
    rw [invNorm,← div_eq_mul_inv,one_le_div hp]
    exact Nat.cast_le.mpr (hB _ hd)
  have hcard : (A.P.card : ℝ) ≤ B * A.mass := by
    rw [← A.mass_eq,Finset.mul_sum]
    simpa using Finset.sum_le_sum h
  rw [mul_comm (W.law.real _),← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ A.pos).mpr hcard) W.positive.le

variable {D : ProductData K} (C : CutData D) (η : ProductIndex K → (𝓞 K)ˣ)
    (W : EntropyWindow e R U)

set_option maxHeartbeats 3000000 in
theorem CutData.seed_word (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (hs : ∀ d ∈ D.family η, (timeMul e d) ⁻¹' W.region ⊆ Ψ)
    (v : E → 𝓞 K) (u : ↥J → 𝓞 K) (hu : ∀ j : ↥J, (u j : K) = (D.a : K)*j.val)
    (hv : ∀ i, ∀ d ∈ D.family η, ∀ j : ↥J, ∃ k, v k = W.site i + D.weak η d * u j)
    {g : SeedCode K n × (↥J → ℝ) → ℝ} (hm : Measurable g) (hg : ∀ z, |g z| ≤ 1)
    (hJ : ∀ j ∈ J, j ≠ 0) {δ : ℝ}
    (hδ : (∫ z, (fitWord (seedFunction g) z - prediction ν 0 z)^2 ∂ν) ≤ δ)
    {B : ℕ} (hB : ∀ d ∈ D.family η, Ideal.absNorm (Ideal.span {d}) ≤ B)
    {L θ S V c : ℝ} (h₁ : rowPacking W.site L) (h₂ : rowPacking v L)
    (hθ : 0 < θ) (hone : θ ≤ 1) (hS : 0 < S) (hV : 0 < V)
    (hsize : ((B : ℝ) + L * (Ideal.absNorm (Ideal.span {D.a}) : ℝ)) * D.mass / C.U * θ ≤ S)
    (hvar : ((B : ℝ) + L) / Fintype.card W.V * ((J.card : ℝ)^2 / (C.U * θ^J.card)) ≤ V)
    {m : ℕ} (hcap : 2 * S ≤ m)
    (hc : Real.log (2 * ((C.seed η).messageBound n B : ℝ)) +
      m * Real.log ((Fintype.card E : ℝ) * 2 + 1) ≤ c) :
    ∃ w : EntropyWord ((C.seed η).state W c), w.error ≤
      2 * (((B : ℝ) / W.law.real Set.univ) * δ + J.card * C.lowerError) + 4 * V := by
  let _ := quotientAlphabet (C.seed η).ne
  obtain ⟨w,hw⟩ := (C.seed η).output W hR hν hΨ (fun d => hs _ d.property)
    v (D.weak η) (fun d j => D.weak η d * u j) (D.query_eq η u hu) hv D.nz (D.weak_eq η)
    hm hg hJ hB h₁ h₂ hθ hone hS hV hsize hvar hcap hc
  refine ⟨w,hw.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_
    (C.deletion_loss η u)) (by norm_num)) le_rfl)⟩
  exact mul_le_mul (transfer_factor (C.seed η) W hB) hδ
    (integral_nonneg fun _ => sq_nonneg _) (div_nonneg (Nat.cast_nonneg _) W.positive.le)

end SarnakK.Seed
