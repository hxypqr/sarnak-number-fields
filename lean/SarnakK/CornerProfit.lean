module

public import SarnakK.CornerBudget

/-!
# The correlation left after finite colour expansion
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

variable {s d C Q u m N H : ℕ} {B E R : ℝ}

theorem gate_lower (hc : 0 < C) (hq : 0 < Q) (hu : 0 < u) (hn : 0 < N)
    (hl : N ≤ 2 * stepDivisor d C u * H) :
    ((↑((2 * stepDivisor d C u * Q)^d) : ℝ))⁻¹ ≤
      (↑(H^d) : ℝ) / ↑((Q*N)^d) := by
  have h := stepDivisor_pos d hc hu
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hp : Q*N ≤ H * (2 * stepDivisor d C u * Q) := by
    calc
      Q*N ≤ Q * (2 * stepDivisor d C u * H) := Nat.mul_le_mul_left Q hl
      _ = _ := by ring
  exact_mod_cast (show (Q*N)^d ≤ H^d * (2 * stepDivisor d C u * Q)^d by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hp d)

set_option maxHeartbeats 1400000 in
theorem corner_profit (s m : ℕ) (hd : 0 < d) (hc : 0 < C) (hq : 0 < Q)
    (hu : 0 < u) (hn : 0 < N) (hb : 0 ≤ B) (hm : (N:ℝ)^d ≤ (C:ℝ) * B)
    (ht : H * stepDivisor d C u ≤ N) (hl : N ≤ 2 * stepDivisor d C u * H)
    (he : E ≤ (u:ℝ) * 10^d * H * (N:ℝ)^(d-1))
    (hr : (u:ℝ)⁻¹/8 * B < R) :
    (↑((Q*N)^d):ℝ) * ((Fintype.card (BitFace s → Fin m) : ℝ) *
      (↑(probeLoss s d C Q u m):ℝ)⁻¹) <
        ((↑(H^d):ℝ) / ↑((Q*N)^d))^s * (R - (B * (↑(32*u):ℝ)⁻¹ + E * 2)) := by
  have hroom := cut_room hu hb (cut_budget hd hc hu hm ht he) hr
  have hg := gate_lower hc hq hu hn hl
  have hL := stepDivisor_pos d hc hu
  have hH : 0 < H := Nat.pos_of_ne_zero (by rintro rfl; simp at hl; omega)
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hroom
    (by positivity : (0:ℝ) < ((↑(H^d):ℝ) / ↑((Q*N)^d))^s))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hg s) (by positivity))
  rw [Fintype.card_fun,Fintype.card_fin]
  let p := m ^ Fintype.card (BitFace s)
  let g := (2 * stepDivisor d C u * Q)^d
  have hg' : 0 < g := by unfold g; positivity
  change (↑((Q*N)^d):ℝ) * ((p:ℝ) * (↑(Q^d*C*(p+1)*(32*u)*g^s):ℝ)⁻¹) ≤
    ((g:ℝ)⁻¹)^s * (B * (↑(32*u):ℝ)⁻¹)
  rw [← mul_assoc, ← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  calc
    _ = (Q:ℝ)^d * (N:ℝ)^d * p := by push_cast; ring
    _ ≤ (Q:ℝ)^d * (C * B) * (p+1:ℝ) := by gcongr; linarith
    _ = _ := by
      push_cast
      field_simp
      rw [mul_assoc,← mul_pow,one_div,inv_mul_cancel₀ (by positivity),one_pow,mul_one]

end SarnakK.DifferenceLaw
