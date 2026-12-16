module

public import SarnakK.HeckeBridgeLiftComparison

/-!
# Extracting one full subcube by averaging translated interior sites
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W] {δ : ℝ}

theorem mean_norm_bound [Nonempty W] {f : W → ℂ} {b : ℝ} (h : ∀ w, ‖f w‖ ≤ b) :
    ‖𝔼 w, f w‖ ≤ b := by
  rw [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by positivity),mul_comm]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun w _ => h w)).trans_eq
    (by simp [nsmul_eq_mul]))

theorem omitted_sites {T : I → V} (ht : Function.Injective T)
    {f : V → ℂ} (hf : ∀ v, ‖f v‖ ≤ 1) :
    ‖(∑ v, f v) - ∑ i, f (T i)‖ ≤ (Fintype.card V:ℝ) - Fintype.card I := by
  let S := Finset.univ.image T
  have he : (∑ v ∈ S, f v) = ∑ i, f (T i) := Finset.sum_image ht.injOn
  rw [← he,← Finset.sum_add_sum_compl S f,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hf i)).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_compl,Finset.card_image_of_injective _ ht,
    Finset.card_univ,Nat.cast_sub (Fintype.card_le_of_injective T ht)]

theorem slide_subcube [Nonempty V] [Nonempty W] (T : I → W → V)
    (ht : ∀ w, Function.Injective (fun i => T i w))
    (hb : (Fintype.card V:ℝ) - Fintype.card I ≤ Fintype.card V * δ)
    (hδ : 0 ≤ δ) {f : V → ℂ} (hf : ∀ v, ‖f v‖ ≤ 1)
    (h : 3*δ < ‖𝔼 v, f v‖) : ∃ i, 2*δ < ‖𝔼 w, f (T i w)‖ := by
  by_contra! hn
  let a (i : I) := 𝔼 w, f (T i w)
  have h₁ : ‖∑ i, a i‖ ≤ (Fintype.card V:ℝ) * (2*δ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hn i)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Fintype.card_le_of_injective _ (ht (Classical.arbitrary W)))) (by positivity)
  have h₂ : ‖(∑ v, f v) - ∑ i, a i‖ ≤ (Fintype.card V:ℝ) * δ := by
    have he := mean_norm_bound (f := fun w => (∑ v, f v)-∑ i, f (T i w))
      (fun w => (omitted_sites (ht w) hf).trans hb)
    rwa [Finset.expect_sub_distrib,Fintype.expect_const,Finset.expect_sum_comm] at he
  rw [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,
    lt_div_iff₀ (by positivity)] at h
  linarith only [h,h₁,h₂,norm_sub_norm_le (∑ v, f v) (∑ i, a i)]

theorem freeze_subcube [Nonempty V] [Nonempty W] (T : I → W → V)
    (ht : ∀ w, Function.Injective (fun i => T i w))
    (hb : (Fintype.card V:ℝ) - Fintype.card I ≤ Fintype.card V * δ)
    (hδ : 0 ≤ δ) {f : V → ℂ} (hf : ∀ v, ‖f v‖ ≤ 1)
    (h : 3*δ < ‖𝔼 v, f v‖)
    (g : I → W → ℂ) (hg : ∀ i w, ‖f (T i w) - g i w‖ ≤ δ) :
    ∃ i, δ < ‖𝔼 w, g i w‖ := by
  obtain ⟨i,hi⟩ := slide_subcube T ht hb hδ hf h
  have he := mean_norm_bound (f := fun w => f (T i w) - g i w) (hg i)
  rw [Finset.expect_sub_distrib] at he
  exact ⟨i,by linarith only [hi,he,norm_sub_norm_le (𝔼 w, f (T i w)) (𝔼 w, g i w)]⟩

end SarnakK.PrimeTransfer.MarkWave
