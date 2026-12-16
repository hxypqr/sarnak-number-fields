module

public import SarnakK.HeckeBridgeJumpConstants

/-!
# Explicit count and tolerances for the energy descent

The count is at most one plus the ratio of the initial energy to
the decrement. The chosen bias depends on the pullback cost but is
independent of the upper energy bound and the sampling accuracy.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer

def jumpCount (δ M T : ℝ) := ⌊32*M*T*(δ⁻¹)^2⌋₊ + 1

def jumpDenom (δ M : ℝ) (m : ℕ) :=
  1 + 4*δ⁻¹ + 64*M*(δ⁻¹)^2 + 12*(m:ℝ)*δ⁻¹

def jumpBias (δ M c : ℝ) (m : ℕ) :=
  (jumpDenom δ M m * (1+c^2)^m)⁻¹

def jumpError (δ M G : ℝ) (m : ℕ) :=
  (1+20*(G+1)*jumpDenom δ M m)⁻¹

variable {δ M T c G : ℝ}

theorem jumpCount_le (hM : 0 < M) (hT : 0 ≤ T) :
    (jumpCount δ M T : ℝ) ≤ 32*M*T*(δ⁻¹)^2 + 1 := by
  rw [jumpCount,Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (by positivity)) _

theorem jumpCount_drop (hδ : 0 < δ) (hM : 0 < M) :
    T < (jumpCount δ M T:ℝ) * ((δ / 4)^2 / M / 2) := by
  rw [← div_lt_iff₀ (by positivity : 0 < (δ/4)^2 / M / 2),jumpCount,
    Nat.cast_add,Nat.cast_one,show T / ((δ/4)^2/M/2) = 32*M*T*(δ⁻¹)^2 by
      field_simp; ring]
  exact Nat.lt_floor_add_one _

theorem jumpDenom_pos (hδ : 0 < δ) (hM : 0 < M) (m : ℕ) :
    0 < jumpDenom δ M m := by unfold jumpDenom; positivity

theorem jumpBias_pos (hδ : 0 < δ) (hM : 0 < M) (c : ℝ) (m : ℕ) :
    0 < jumpBias δ M c m := by
  have := jumpDenom_pos hδ hM m
  unfold jumpBias
  positivity

theorem jump_inv_scale {a b D : ℝ} (hb : 0 < b) (hd : 0 < D)
    (h : a*b⁻¹ ≤ D) : a*D⁻¹ ≤ b := by
  rw [mul_inv_le_iff₀ hd,mul_comm]
  exact (mul_inv_le_iff₀ hb).mp h

theorem jumpDenom_controls (hδ : 0 < δ) (hM : 0 < M) (m : ℕ) :
    let ε := (jumpDenom δ M m)⁻¹
    ε ≤ δ/4 ∧ 4*ε ≤ (δ/4)^2/M ∧ 12*(m:ℝ)*ε ≤ δ := by
  have hd := jumpDenom_pos hδ hM m
  have h₁ : 0 ≤ 4*δ⁻¹ := by positivity
  have h₂ : 0 ≤ 64*M*(δ⁻¹)^2 := by positivity
  have h₃ : 0 ≤ 12*(m:ℝ)*δ⁻¹ := by positivity
  refine ⟨?_,jump_inv_scale (by positivity) hd ?_,jump_inv_scale hδ hd ?_⟩
  · have h := jump_inv_scale hδ hd (show 4*δ⁻¹ ≤ jumpDenom δ M m by unfold jumpDenom; linarith)
    linarith
  · rw [show 4*((δ/4)^2/M)⁻¹ = 64*M*(δ⁻¹)^2 by field_simp; ring]
    unfold jumpDenom
    linarith
  unfold jumpDenom
  linarith

set_option maxHeartbeats 800000 in
def calibratedJump (hδ : 0 < δ) (hM : 0 < M) (T c : ℝ) (hG : 0 ≤ G) :
    JumpParameters δ M T c G := by
  let m := jumpCount δ M T
  have hd := jumpDenom_pos hδ hM m
  obtain ⟨hs,hd',hb⟩ := jumpDenom_controls hδ hM m
  refine ⟨m,(jumpDenom δ M m)⁻¹,jumpError δ M G m,jumpBias δ M c m,
    inv_pos.mpr hd,by unfold jumpError; positivity,jumpBias_pos hδ hM _ _,
    hs,hd',hb,jumpCount_drop hδ hM,?_,?_,?_⟩
  · exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  · have he : 0 < 1+20*(G+1)*jumpDenom δ M m := by positivity
    have hu := jump_inv_scale (inv_pos.mpr hd) he (a := 20*(G+1))
      (by rw [inv_inv]; exact le_add_of_nonneg_left zero_le_one)
    unfold jumpError
    linarith only [hu]
  unfold residualCost jumpBias
  rw [one_mul,mul_inv_rev,mul_inv_cancel_left₀ (by positivity)]

end SarnakK.PrimeTransfer
