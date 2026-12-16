module

public import SarnakK.CharBridgeTwist
public import SarnakK.CharBridgeProfile

/-! # Summation over angular characters after the reciprocal estimate -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Set
open scoped ContDiff

section
variable {I : Type*} {d N : ℕ} {H : I → ℕ} {L C₀ r R : ℝ}

theorem pointwise_radial_sum {f : I → ℝ → ℂ}
    (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hfin : ∀ k, Set.Finite {i | H i = k})
    (hcard : ∀ k, (Set.ncard {i | H i = k} : ℝ) ≤ C₀ * (1 + (k : ℝ)) ^ d)
    (hm : ∀ i, ∀ j ≤ N+2, ∀ x : ℝ, 0 < x →
      ‖radial^[j] (f i) x‖ ≤ L / (1 + (H i : ℝ))^(N + (d+2))) :
    ∀ x : ℝ, 0 < x → Summable (fun i => f i x) := by
  intro x hx
  apply Summable.of_norm
  refine (sum_by_shells H d (fun i => ‖f i x‖) hC₀ hL hfin hcard (fun _ => norm_nonneg _) ?_).1
  intro i
  refine (hm i 0 (Nat.zero_le _) x hx).trans ?_
  exact div_le_div_of_nonneg_left hL (by positivity)
    (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by omega))

theorem sum_signed_modes {f : I → ℝ → ℂ} {g : I → ℂ} {z : ℂ} {t A B T X : ℝ}
    (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hfin : ∀ k, Set.Finite {i | H i = k})
    (hcard : ∀ k, (Set.ncard {i | H i = k} : ℝ) ≤ C₀ * (1 + (k : ℝ)) ^ d)
    (hr : 0 < r) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hs : ∀ i x, f i x ≠ 0 → x ∈ Icc r R)
    (hm : ∀ i, ∀ j ≤ N+2, ∀ x : ℝ, 0 < x →
      ‖radial^[j] (f i) x‖ ≤ L / (1 + (H i : ℝ))^(N + (d+2)))
    (hA : 0 ≤ A) (hB : 0 < B) (hT : 0 < T) (hX : 0 < X) (hz : HasSum g z)
    (hg : ∀ i, ‖g i‖ ≤ A * (B * (T * (1 + (H i : ℝ))))^N *
      highMellinCost N (twistNorm t (f i)) * X ^ (15/16 : ℝ) / 2) :
    ‖z‖ ≤ C₀ * A * highRadialFactor r R N * L * (B*T)^N * (1 + |t|)^(N+2) * X^(15/16 : ℝ) := by
  let E := A * highRadialFactor r R N * L * (B*T)^N * (1 + |t|)^(N+2) * X^(15/16 : ℝ) / 2
  have hE : 0 ≤ E := by
    have := highRadialFactor_pos r R N
    unfold E
    positivity
  have hh (i : I) : ‖g i‖ ≤ E / (1 + (H i : ℝ))^(d+2) := by
    have hM : 0 ≤ L / (1 + (H i : ℝ))^(N + (d+2)) := by positivity
    have hw := highMellinCost_twist hr (hf i) (hs i) t N hM (hm i)
    refine (hg i).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
    unfold E
    rw [← mul_assoc B T, mul_pow (B*T),pow_add (1 + (H i : ℝ)) N]
    have hx : 0 < 1 + (H i : ℝ) := by positivity
    field_simp
  have hb := (sum_by_shells H d (fun i => ‖g i‖) hC₀ hE hfin hcard
    (fun _ => norm_nonneg _) hh).2
  rw [← hz.tsum_eq]
  refine ((norm_tsum_le_tsum_norm hz.summable.norm).trans hb).trans_eq ?_
  unfold E
  ring

end
end SarnakK.Hecke
