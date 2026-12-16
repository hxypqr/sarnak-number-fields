module

public import SarnakK.EdgeJoint

/-!
# A single proportional smoothing radius for every marked edge at a window scale
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

theorem scale_bounds {c L B X : ℝ} {H N : ℕ}
    (hc : 0 < c) (hL : 0 < L) (hB : 0 < B) (hX : 0 < X) (hH : 0 < H)
    (hs : (6*L*(16*L/c))*B < (N:ℝ)) (h₀ : (16*L/c*B)⁻¹ ≤ X)
    (h₁ : 8*(16*L/c*B)*H ≤ X) :
    let r := 16*L/c*B*H/X
    (X^2)⁻¹ ≤ r ∧ r ≤ 1/8 ∧ 6*L*X*r < N*(H:ℝ) ∧ 8*L*(B*H) < c*r*X := by
  let k := 16*L/c*B
  have hk : 0 < k := by unfold k; positivity
  have hn : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ ≤ k / X := by
        rw [← inv_pow,sq,← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right ((inv_anti₀ (inv_pos.mpr hk) h₀).trans_eq (inv_inv k)) hX.le
      _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right hk.le hn) hX.le
  · rw [div_le_div_iff₀ hX (by norm_num),one_mul,mul_comm _ (8:ℝ),← mul_assoc]
    exact h₁
  · refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right hs (show 0 < (H:ℝ) by positivity))
    field_simp
  · rw [mul_assoc c,div_mul_cancel₀ _ hX.ne']
    calc
      _ < 16*L*(B*H) := by gcongr; norm_num
      _ = _ := by field_simp

theorem radius_scale (d : ℕ) {k X κ : ℝ} {H : ℕ} (hk : 0 < k)
    (hX : 0 < X) (hH : 0 < H) :
    edgeScale d (k*H/X) κ = edgeScale d k κ * (X/(H:ℝ))^d ∧
    (k*H/X)⁻¹^d = k⁻¹^d*(X/(H:ℝ))^d := by
  have h (a : ℝ) (ha : 0 < a) : (a*H/X)⁻¹^d = a⁻¹^d*(X/(H:ℝ))^d := by
    rw [← mul_pow,inv_div]
    congr 1
    field_simp
  refine ⟨?_,h k hk⟩
  unfold edgeScale
  rw [← mul_div_assoc,← mul_assoc,h _ (by positivity)]
  ring

end SarnakK.PrimeTransfer.ArchPeriod
