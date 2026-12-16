module

public import SarnakK.SignBridgeProbes

/-!
# Rotating a component correlation into a real score
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

private theorem align_norm (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ (c*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1,norm_one,by simp [hz]⟩
  have hn := norm_ne_zero_iff.mpr hz
  refine ⟨conj z / (‖z‖ : ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self hn]
  · rw [div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_div,Complex.ofReal_re,sq,mul_div_cancel_right₀ _ hn]

variable {V : Type} [Fintype V]

private theorem component_scores (F v : V → ℂ) :
    2 * (∑ i, ((F i).re : ℂ) * v i).re =
        score F v + score F (fun i => conj (v i)) ∧
    2 * (∑ i, ((F i).im : ℂ) * v i).re =
        score F (fun i => Complex.I * v i) +
        score F (fun i => Complex.I * conj (v i)) := by
  constructor <;>
    rw [Complex.re_sum,Finset.mul_sum,score,score,← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;>
    intro i _ <;>
    simp [dot] <;>
    ring

theorem score_of_component (F v : V → ℂ) {W : Set (V → ℂ)}
    (hw : ∀ c : ℂ, ‖c‖ = 1 →
      (fun i => c * v i) ∈ W ∧ (fun i => c * conj (v i)) ∈ W)
    {δ : ℝ} (h : δ ≤ ‖∑ i, ((F i).re : ℂ) * v i‖ ∨
      δ ≤ ‖∑ i, ((F i).im : ℂ) * v i‖) :
    ∃ w ∈ W, δ ≤ score F w := by
  by_contra! h'
  rcases h with h|h
  · obtain ⟨c,hc,he⟩ := align_norm (∑ i, ((F i).re : ℂ) * v i)
    rw [Finset.mul_sum] at he
    simp only [mul_left_comm c] at he
    have hu := (component_scores F (fun i => c * v i)).1
    rw [he] at hu
    simp only [map_mul] at hu
    linarith only [hu,h,h' _ (hw c hc).1,h' _ (hw (conj c) (by simpa using hc)).2]
  · obtain ⟨c,hc,he⟩ := align_norm (∑ i, ((F i).im : ℂ) * v i)
    rw [Finset.mul_sum] at he
    simp only [mul_left_comm c] at he
    have hu := (component_scores F (fun i => c * v i)).2
    rw [he] at hu
    simp only [map_mul,← mul_assoc] at hu
    linarith only [hu,h,h' _ (hw (Complex.I*c) (by simp [hc])).1,
      h' _ (hw (Complex.I*conj c) (by simp [hc])).2]

theorem score_component_word {A : Type} {B : Finset A} (F : ↥B → ℂ) (v : A → ℂ)
    {W : Set (↥B → ℂ)}
    (hw : ∀ c : ℂ, ‖c‖ = 1 →
      (fun i => c * v i.val) ∈ W ∧ (fun i => c * conj (v i.val)) ∈ W)
    {δ : ℝ} (hB : 0 < B.card)
    (h : δ ≤ ‖𝔼 x ∈ B, ((extendWord F x).re : ℂ) * v x‖ ∨
      δ ≤ ‖𝔼 x ∈ B, ((extendWord F x).im : ℂ) * v x‖) :
    ∃ w ∈ W, δ * Fintype.card ↥B ≤ score F w := by
  refine score_of_component F (fun i => v i.val) hw ?_
  rw [Fintype.card_coe]
  have ht (i : ↥B) : extendWord F i.val = F i := by
    rw [extendWord,dite_eq_left i.property]
  have he (g : ℂ → ℝ) (hg : δ ≤ ‖𝔼 x ∈ B, (g (extendWord F x) : ℂ) * v x‖) :
      δ * B.card ≤ ‖∑ i : ↥B, (g (F i) : ℂ) * v i.val‖ := by
    rw [Finset.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,
      le_div_iff₀ (by exact_mod_cast hB : 0 < (B.card:ℝ)),← Finset.sum_coe_sort] at hg
    simpa only [ht] using hg
  exact h.imp (he Complex.re) (he Complex.im)

end SarnakK.PrimeTransfer.MarkWave
