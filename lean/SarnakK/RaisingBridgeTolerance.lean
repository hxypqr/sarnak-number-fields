module

public import SarnakK.RaisingBridgeAssemble

/-!
# A scalar criterion for the sampling budget

Only three error terms must be small. The upper bounds for the
second moment and the size of the integrand may be fixed before
choosing the tolerance.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real Filter Topology

def envelopeLoss (C Q b : ℝ) : ℝ :=
  2 * √(√b * Q) + 2 * C * √b + √((√Q + C) * b)

theorem sampling_tolerance {ε : ℝ} (he : 0 < ε) (C Q g : ℝ) :
    ∃ b : ℝ, 0 < b ∧ b + g * √b ≤ ε ∧ b + g * envelopeLoss C Q b ≤ ε := by
  let f (b : ℝ) := b + g * √b
  let j (b : ℝ) := b + g * envelopeLoss C Q b
  have hf : Continuous f := by unfold f; fun_prop
  have hj : Continuous j := by unfold j envelopeLoss; fun_prop
  have h₁ : f 0 < ε := by simpa [f] using he
  have h₂ : j 0 < ε := by simpa [j,envelopeLoss] using he
  have h : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b ∧ f b < ε ∧ j b < ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hf.continuousAt.preimage_mem_nhds (gt_mem_nhds h₁)),mem_nhdsWithin_of_mem_nhds
      (hj.continuousAt.preimage_mem_nhds (gt_mem_nhds h₂))] with b hb hf' hj'
    exact ⟨hb,hf',hj'⟩
  obtain ⟨b,hb,hf',hj'⟩ := h.exists
  exact ⟨b,hb,hf'.le,hj'.le⟩

theorem sampling_of_small {s δ B H M A C L m θ Z n ε b Q g : ℝ}
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hb : 0 < b) (hQ : 0 ≤ Q)
    (h₁ : b + g * √b ≤ ε) (h₂ : b + g * envelopeLoss C Q b ≤ ε)
    (hg : s * H^2 * max C 1 ≤ g)
    (hq : L * (C ^ 2 + m * A * C) ≤ Q)
    (hz : 2 * (δ * s * B^2) + 2 / n * (H * M)^2 ≤ b)
    (hd : 4 * (m * (log L + Z / θ)) ≤ b)
    (hp : 2 * A * (θ * Z) ≤ b) :
    samplingBudget s δ B H M A C L m θ Z n ε := by
  have hn : 0 ≤ s * H^2 * max C 1 := by positivity
  have hd' := sqrt_le_sqrt hd
  have hn' := hn.trans hg
  have hq' := sqrt_le_sqrt hq
  have hs₁ := mul_le_mul_of_nonneg_left hq (sqrt_nonneg (4 * (m * (log L + Z / θ))))
  have hs₂ : √(4 * (m * (log L + Z / θ))) * (L * (C ^ 2 + m * A * C)) ≤ √b * Q := by
    exact hs₁.trans (mul_le_mul_of_nonneg_right hd' hQ)
  have hs₃ := (mul_le_mul_of_nonneg_left hp (add_nonneg (sqrt_nonneg _) hC)).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left hq' C) hb.le)
  constructor
  · exact (add_le_add hz (mul_le_mul hg hd' (sqrt_nonneg _) hn')).trans h₁
  refine (add_le_add hz (mul_le_mul hg ?_ (by positivity) hn')).trans h₂
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs₂) (by norm_num))
    (mul_le_mul_of_nonneg_left hd' (by positivity))) (sqrt_le_sqrt hs₃)

end SarnakK.PrimeTransfer
