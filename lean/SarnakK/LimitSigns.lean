module

public import SarnakK.CompactOrbit

/-!
# The limiting sign process has values in the two-point alphabet

For a fixed field shift, the sign convention at zero can affect at most
one summand on any finite window. Passing the continuous nonnegative
defect to the weak limit removes this exceptional value. Countability
then gives one full-measure set valid for every field shift.
-/

@[expose] public section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

private theorem sign_defect_sum (e : Coordinates K) (S : Finset (𝓞 K)) (r : K) :
    ∑ n ∈ S, (1 - |readSign r (state e n)|) ≤ 1 := by
  have hc : (S.filter (fun n : 𝓞 K => (n : K) + r = 0)).card ≤ 1 := by
    simpa using exceptional_count S {r}
  calc
    _ ≤ ∑ n ∈ S, if (n : K) + r = 0 then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases h : (n : K) + r = 0
      · rw [ite_eq_left h]
        exact sub_le_self _ (abs_nonneg _)
      rw [ite_eq_right h, readSign_state, orbit]
      have hs : |sign ((n : K) + r)| = 1 := by
        have he : (|sign ((n : K) + r)| - 1) * (|sign ((n : K) + r)| + 1) = 0 := by
          calc
            _ = |sign ((n : K) + r)| ^ 2 - 1 := by ring
            _ = 0 := by rw [sq_abs, sq, sign_square h, sub_self]
        have hp : 0 < |sign ((n : K) + r)| + 1 := by positivity
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp.ne')
      simp only [hs, sub_self, le_refl]
    _ = ((S.filter (fun n : 𝓞 K => (n : K) + r = 0)).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ _ := by exact_mod_cast hc

variable (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))
    (μ : Measure (CompactOrbit K)) [IsFiniteMeasure μ]
    (R : ℕ → ℝ) {l : Filter ℕ} [l.NeBot] (hR : Tendsto R l atTop)
    (hlim : ∀ g : CompactOrbit K →ᵇ ℝ, Tendsto (fun j =>
      (∑ n ∈ region e Ω (R j), g (state e n)) / (R j) ^ Module.finrank ℚ K) l
      (𝓝 (∫ x, g x ∂μ)))

include hR hlim

theorem ae_abs_readSign_eq_one (r : K) :
    ∀ᵐ x ∂μ, |readSign r x| = 1 := by
  letI : BorelSpace (CompactOrbit K) := compactOrbit_borel K
  let g : CompactOrbit K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => 1 - |readSign r x|, continuous_const.sub (continuous_readSign r).abs⟩
  have hg : (0 : CompactOrbit K → ℝ) ≤ ⇑g := fun x => sub_nonneg.mpr (abs_readSign_le r x)
  have hp : Tendsto (fun x : ℝ => x ^ Module.finrank ℚ K) atTop atTop :=
    tendsto_pow_atTop (Module.finrank_pos : 0 < Module.finrank ℚ K).ne'
  have hpow : Tendsto (fun j => (R j) ^ Module.finrank ℚ K) l atTop := hp.comp hR
  have hsmall : Tendsto (fun j => 1 / (R j) ^ Module.finrank ℚ K) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hu : (∫ x, g x ∂μ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto (hlim g) hsmall ?_
    filter_upwards [hR.eventually (eventually_gt_atTop 0)] with j hj
    exact div_le_div_of_nonneg_right (sign_defect_sum e (region e Ω (R j)) r) (by positivity)
  have hz : (∫ x, g x ∂μ) = 0 := le_antisymm hu (integral_nonneg hg)
  have hae := (integral_eq_zero_iff_of_nonneg hg
    (BoundedContinuousFunction.integrable μ g)).mp hz
  filter_upwards [hae] with x hx
  change 1 - |readSign r x| = 0 at hx
  exact (sub_eq_zero.mp hx).symm

theorem ae_all_abs_readSign_eq_one :
    ∀ᵐ x ∂μ, ∀ r : K, |readSign r x| = 1 := by
  letI : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  exact ae_all_iff.mpr (ae_abs_readSign_eq_one e Ω μ R hR hlim)

end SarnakK.OrdinaryLaw
