module

public import SarnakK.SignBridgeFlatDiagonal

/-!
# An explicit lower density from an upper spectral bound
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators ComplexConjugate Classical

open Frequency RobustSet Overlap MeasureTheory

variable {Y N C ε m ρ L V E : ℝ}

theorem extract {α : Type} (S : Finset α) (v b : α → ℝ)
    (hY : 0 < Y) (hN : 0 < N) (hr : 0 < ρ) (hm : 0 < m) (hL : 0 < L)
    (hs : ρ*Y*N^2 ≤ ∑ p ∈ S, b p) (hv : (∑ p ∈ S, v p) ≤ m*(L*Y)) :
    ∃ p ∈ S, ρ/(2*m*L)*v p*N^2 < b p := by
  by_contra! h
  have h₁ := hs.trans (Finset.sum_le_sum h)
  rw [← Finset.sum_mul,← Finset.mul_sum] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv
    (by positivity)) (sq_nonneg N))
  have he : ρ/(2*m*L)*(m*(L*Y))*N^2 = ρ*Y*N^2/2 := by field_simp
  rw [he] at h₂
  exact (half_lt_self (by positivity : 0 < ρ*Y*N^2)).not_ge h₂

theorem concentrated (hY : 0 < Y) (hN : 0 < N) (hr : 0 < ρ)
    (hm : 0 < m) (hL : 0 < L) (hc : 0 < C) (hv : 0 ≤ V)
    (he : ε ≤ ρ/(4*m*L)) (hb : ρ/(2*m*L)*V*N^2 < E)
    (hd : (1/Y)*(1/Y)*(Y/N^2)*E ≤ C*(1/Y*V)^2 + ε*(1/Y*V)) :
    ρ^2/(8*C*(m*L)^2)*Y*N^2 ≤ E := by
  let r := ρ/(4*m*L)
  have hr' : 0 < r := by unfold r; positivity
  have ht : 2*r = ρ/(2*m*L) := by unfold r; field_simp; norm_num
  have hh := (mul_lt_mul_of_pos_left hb (by positivity : 0 < (1/Y)*(1/Y)*(Y/N^2))).trans_le hd
  rw [← ht] at hh hb
  have hu : (1/Y)*(1/Y)*(Y/N^2)*(2*r*V*N^2) = 2*r*(1/Y*V) := by field_simp
  rw [hu] at hh
  have hx : r < C*(1/Y*V) := by
    by_contra! h
    change ε ≤ r at he
    linarith only [hh,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/Y*V),
      mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1/Y*V)]
  have h₁ : r/C*Y ≤ V := by
    rw [← le_div_iff₀ hY,div_le_iff₀ hc]
    rw [one_div,inv_mul_eq_div,mul_comm] at hx
    exact hx.le
  refine le_trans ?_ hb.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
    (by positivity)) (sq_nonneg N))
  exact le_of_eq (by unfold r; field_simp; ring)

end SarnakK.Flatten
