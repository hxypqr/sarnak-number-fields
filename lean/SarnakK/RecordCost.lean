module

public import SarnakK.WordEnvelope

/-!
# Vanishing cost of a common observation

The two factors in the exceptional contribution are both controlled
by exp(C/(2b)). This leaves a bound linear in b, even for growing C.
The remaining dictionary cost is proportional to C times the tolerance.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open Filter Topology

/-- Uniform exponential-tail estimate, with no upper bound on C or M. -/
theorem recordCost_tail {M C b ε : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (hb : 0 < b)
    (hlog : b * Real.log M ≤ C / 2) :
    0 ≤ recordCost M C b ε - 384 * C * ε ∧
      recordCost M C b ε - 384 * C * ε ≤ 72 * b := by
  let a := Real.exp (C / (2 * b))
  have ha : 0 < a := Real.exp_pos _
  have hm : M ≤ a := by
    apply (Real.log_le_iff_le_exp hM).mp
    rw [le_div_iff₀ (by positivity : 0 < 2 * b)]
    linarith only [hlog]
  have hc : C ≤ 2 * b * a := by
    rw [mul_comm (2 * b), ← div_le_iff₀ (by positivity : 0 < 2 * b)]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have he : Real.exp (-C / b) = (a * a)⁻¹ := by
    unfold a
    rw [← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  rw [recordCost, add_sub_cancel_left]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 2 * (4 * (a * b) + 4 * (4 * (2 * b * a))) * (a * Real.exp (-C / b)) := by
      gcongr
    _ = 72 * b := by rw [he]; field_simp; ring

variable {α : Type} {l : Filter α} {M C b ε : α → ℝ}

/-- The size of the prime set only enters through b times its logarithm. -/
theorem recordCost_tendsto
    (hM : ∀ᶠ i in l, 0 < M i) (hC : ∀ᶠ i in l, 1 ≤ C i) (hp : ∀ᶠ i in l, 0 < b i)
    (hb : Tendsto b l (𝓝 0)) (hlog : Tendsto (fun i => b i * Real.log (M i)) l (𝓝 0))
    (hε : Tendsto (fun i => C i * ε i) l (𝓝 0)) :
    Tendsto (fun i => recordCost (M i) (C i) (b i) (ε i)) l (𝓝 0) := by
  let d (i : α) := recordCost (M i) (C i) (b i) (ε i) - 384 * C i * ε i
  have hd : ∀ᶠ i in l, 0 ≤ d i ∧ d i ≤ 72 * b i := by
    filter_upwards [hM, hC, hp, hlog.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
      with i hm hc hpos hsmall
    have hhalf : b i * Real.log (M i) < 1/2 := hsmall
    exact recordCost_tail hm (zero_le_one.trans hc) hpos
      (hhalf.le.trans (div_le_div_of_nonneg_right hc (by norm_num)))
  have ht : Tendsto d l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (hd.mono fun _ h => h.1) (hd.mono fun _ h => h.2)
    simpa only [mul_zero] using hb.const_mul (72 : ℝ)
  have hu : Tendsto (fun i => 384 * C i * ε i) l (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using hε.const_mul (384 : ℝ)
  simpa only [d, sub_add_cancel, zero_add] using ht.add hu

/-- Choose the tolerance in the finite observation theorem directly
from the dictionary size J and number M of top primes. -/
theorem dictionary_budget {J : α → ℝ}
    (hM : ∀ᶠ i in l, 0 < M i) (hJ : ∀ᶠ i in l, 1 ≤ J i)
    (hC : ∀ᶠ i in l, 1 ≤ C i) (hp : ∀ᶠ i in l, 0 < b i)
    (hb : Tendsto b l (𝓝 0)) (hlog : Tendsto (fun i => b i * Real.log (M i)) l (𝓝 0))
    (hsize : Tendsto (fun i => (C i)^2 * Real.log (2 * J i) / M i) l (𝓝 0)) :
    ∃ τ : α → ℝ, (∀ᶠ i in l, 0 < τ i ∧ τ i ≤ 1/2 ∧ Real.log (2 * J i) ≤ M i * (τ i)^2) ∧
      Tendsto (fun i => recordCost (M i) (C i) (b i) (τ i)) l (𝓝 0) := by
  let τ (i : α) := Real.sqrt (Real.log (2 * J i) / M i)
  have ht : Tendsto (fun i => C i * τ i) l (𝓝 0) := by
    have h := hsize.sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [hC] with i hc
    unfold τ
    rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (zero_le_one.trans hc)]
  refine ⟨τ, ?_, recordCost_tendsto hM hC hp hb hlog ht⟩
  filter_upwards [hM, hJ, hC, ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with i hm hj hc hsmall
  have hpos := div_pos (Real.log_pos (by linarith only [hj] : 1 < 2 * J i)) hm
  have hτ : 0 < τ i := Real.sqrt_pos.mpr hpos
  have hhalf : C i * τ i < 1/2 := hsmall
  refine ⟨hτ, (le_mul_of_one_le_left hτ.le hc).trans hhalf.le, ?_⟩
  unfold τ
  rw [Real.sq_sqrt hpos.le, mul_div_cancel₀ _ hm.ne']

/-- Once the two row errors and boundary terms vanish, the common
prediction error vanishes as well. L permits a fixed window mass bound. -/
theorem common_error_tendsto {mean double single boundary : α → ℝ} {L : ℝ}
    (hn : ∀ᶠ i in l, 0 ≤ mean i)
    (h : ∀ᶠ i in l, mean i ≤ 4 * double i + 2 * single i +
      L * recordCost (M i) (C i) (b i) (ε i) + boundary i)
    (hd : Tendsto double l (𝓝 0)) (hs : Tendsto single l (𝓝 0))
    (ht : Tendsto boundary l (𝓝 0))
    (hc : Tendsto (fun i => recordCost (M i) (C i) (b i) (ε i)) l (𝓝 0)) :
    Tendsto mean l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ hn h
  simpa only [mul_zero, zero_add] using
    (((hd.const_mul (4 : ℝ)).add (hs.const_mul (2 : ℝ))).add (hc.const_mul L)).add ht

end SarnakK.RecordFit
