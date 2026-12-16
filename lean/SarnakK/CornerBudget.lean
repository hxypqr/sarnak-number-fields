module

public import SarnakK.CornerTransfer
public import SarnakK.TowerCosts

/-!
# Quantitative losses for sampling near a cut
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

def stepDivisor (d C u : ℕ) := 64 * C * 10^d * u^2

def probeLoss (s d C Q u m : ℕ) :=
  (Q^d * C) * (m ^ Fintype.card (BitFace s) + 1) * (32*u) *
    ((2 * stepDivisor d C u * Q)^d)^s

theorem stepDivisor_pos {C u : ℕ} (d : ℕ) (hc : 0 < C) (hu : 0 < u) :
    0 < stepDivisor d C u := by unfold stepDivisor; positivity

theorem probeLoss_pos {C Q u : ℕ} (s d m : ℕ) (hc : 0 < C) (hq : 0 < Q) (hu : 0 < u) :
    0 < probeLoss s d C Q u m := by unfold probeLoss stepDivisor; positivity

theorem step_sample {L N : ℕ} (hl : 0 < L) (hn : L ≤ N) :
    0 < N/L ∧ N/L ≤ N ∧ (N/L)*L ≤ N ∧ N ≤ 2*L*(N/L) := by
  have h := Nat.div_pos hn hl
  refine ⟨h,Nat.div_le_self _ _,Nat.div_mul_le_self _ _,?_⟩
  calc
    N ≤ L * (N/L+1) := (Nat.lt_mul_div_succ N hl).le
    _ ≤ L * (2 * (N/L)) := Nat.mul_le_mul_left L (by omega)
    _ = _ := by ring

variable {d C u N H Q s m : ℕ} {B E R : ℝ}

set_option maxHeartbeats 600000 in
theorem cut_budget (hd : 0 < d) (hc : 0 < C) (hu : 0 < u)
    (hm : N^d ≤ (C:ℝ) * B) (ht : H * stepDivisor d C u ≤ N)
    (he : E ≤ (u:ℝ) * 10^d * H * (N:ℝ)^(d-1)) :
    E * 2 ≤ B * ((↑(32*u) : ℝ)⁻¹) := by
  have hl : (H:ℝ) * (64 * C * 10^d * (u:ℝ)^2) ≤ (N:ℝ) := by
    unfold stepDivisor at ht
    exact_mod_cast ht
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < C)
  calc
    _ ≤ C * ((u * (10:ℝ)^d * H * (N:ℝ)^(d-1)) * 2 * (↑(32*u):ℝ)) := by gcongr
    _ = H * (64 * C * 10^d * (u:ℝ)^2) * (N:ℝ)^(d-1) := by push_cast; ring
    _ ≤ (N:ℝ) * (N:ℝ)^(d-1) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = (N:ℝ)^d := by rw [← pow_succ',Nat.sub_add_cancel hd]
    _ ≤ _ := hm

theorem cut_room (hu : 0 < u) (hb : 0 ≤ B)
    (he : E * 2 ≤ B * ((↑(32*u) : ℝ)⁻¹)) (hr : (u:ℝ)⁻¹/8 * B < R) :
    B * ((↑(32*u) : ℝ)⁻¹) < R - (B * ((↑(32*u) : ℝ)⁻¹) + E * 2) := by
  have hid : (u:ℝ)⁻¹/8 * B = 4 * (B * ((↑(32*u):ℝ)⁻¹)) := by
    push_cast
    field_simp
    ring
  rw [hid] at hr
  have : 0 ≤ B * ((↑(32*u):ℝ)⁻¹) := by positivity
  linarith

end SarnakK.DifferenceLaw
