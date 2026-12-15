module

public import Mathlib

/-!
# Uniform complex observables

Adapted from `real_to_complex` in Norm90732/sarnak-lean, proof/SarnakBlocks.lean,
credit @58trgrgy2s-oss (Left to Solve), Apache-2.0. The two real thresholds
here are chosen before the starting point, with a general real normalizer.
-/

@[expose] public section

namespace SarnakK
open Filter Topology

variable {G X : Type} {A : ℝ → Finset G} {W : ℝ → ℝ} {a : G → ℝ} {T : G → X → X}

theorem uniform_complex [MetricSpace X] [CompactSpace X]
    (hW : ∀ᶠ R in atTop, 0 < W R)
    (hr : ∀ g : X → ℝ, Continuous g → (∀ x, |g x| ≤ 1) →
      ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop, ∀ x : X,
        |∑ n ∈ A R, a n * g (T n x)| ≤ η * W R)
    (f : X → ℂ) (hf : Continuous f) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ x : X,
      ‖(∑ n ∈ A R, (a n : ℂ) * f (T n x)) / (W R : ℂ)‖ < ε := by
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hf.continuousOn
  let K : ℝ := max B 0 + 1
  have hK : 0 < K := by unfold K; positivity
  have hfK (y : X) : ‖f y‖ ≤ K :=
    (hB y (Set.mem_univ y)).trans (by unfold K; linarith [le_max_left B 0])
  let g₁ : X → ℝ := fun y => (f y).re / K
  let g₂ : X → ℝ := fun y => (f y).im / K
  have hc₁ : Continuous g₁ := (Complex.continuous_re.comp hf).div_const K
  have hc₂ : Continuous g₂ := (Complex.continuous_im.comp hf).div_const K
  have hb₁ (y : X) : |g₁ y| ≤ 1 := by
    unfold g₁
    rw [abs_div, abs_of_pos hK, div_le_one hK]
    exact (Complex.abs_re_le_norm _).trans (hfK y)
  have hb₂ (y : X) : |g₂ y| ≤ 1 := by
    unfold g₂
    rw [abs_div, abs_of_pos hK, div_le_one hK]
    exact (Complex.abs_im_le_norm _).trans (hfK y)
  intro ε hε
  let η := ε / (4 * K)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hW, hr g₁ hc₁ hb₁ η hη, hr g₂ hc₂ hb₂ η hη] with R hR h₁ h₂
  intro x
  let S := ∑ n ∈ A R, (a n : ℂ) * f (T n x)
  have hre : S.re = K * ∑ n ∈ A R, a n * g₁ (T n x) := by
    unfold S
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [g₁, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp
  have him : S.im = K * ∑ n ∈ A R, a n * g₂ (T n x) := by
    unfold S
    rw [Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [g₂, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_lt_iff₀ hR]
  calc
    ‖S‖ ≤ |S.re| + |S.im| := Complex.norm_le_abs_re_add_abs_im S
    _ ≤ K * (η * W R) + K * (η * W R) := by
      rw [hre, him, abs_mul, abs_mul, abs_of_pos hK]
      exact add_le_add (mul_le_mul_of_nonneg_left (h₁ x) hK.le)
        (mul_le_mul_of_nonneg_left (h₂ x) hK.le)
    _ = ε / 2 * W R := by unfold η; field_simp; ring
    _ < ε * W R := mul_lt_mul_of_pos_right (half_lt_self hε) hR

/-- The real supremum is zero on an empty index type. The eventual uniform
bound also bounds the supremum on nonempty spaces without a compactness lemma. -/
theorem tendsto_iSup_of_uniform {u : ℝ → X → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ x : X, ‖u R x‖ < ε) :
    Tendsto (fun R => ⨆ x : X, ‖u R x‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with R hR
  have h₀ : 0 ≤ ⨆ x : X, ‖u R x‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]
  exact lt_of_le_of_lt (Real.iSup_le (fun x => (hR x).le) (half_pos hε).le) (half_lt_self hε)

end SarnakK
