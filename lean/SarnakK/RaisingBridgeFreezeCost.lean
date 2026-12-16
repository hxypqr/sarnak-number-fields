module

public import SarnakK.RaisingBridgeHorizontalFamily

/-!
# Explicit polynomial losses for horizontal freezing

Use D^6 subdivisions per half side and inverse cubic accuracy for
the parameter. The total noise becomes smaller than half the original
lower bound as soon as D dominates the fixed first-moment constant.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

variable {D A : ℕ}

def freezeCost (K : Type) [Field K] [NumberField K] (A : ℕ) :=
  7 * Module.finrank ℚ K + 3 + A

omit [NumberField K] in
theorem freeze_accuracy {C : ℝ} (hD : 2 ≤ D) (hC : C ≤ (D:ℝ)) :
    C * (D+1:ℝ) / ((D^6:ℕ):ℝ) ≤ ((D:ℝ)^3)⁻¹ ∧ ((D:ℝ)^3)⁻¹ ≤ 1 := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
  have h₀ : (1:ℝ) ≤ D := by linarith
  have hp := zero_lt_one.trans_le h₀
  refine ⟨?_,inv_le_one_of_one_le₀ (one_le_pow₀ h₀)⟩
  rw [Nat.cast_pow,div_le_iff₀ (by positivity),
    show (D:ℝ)^6 = (D:ℝ)^3*(D:ℝ)^3 by ring,inv_mul_cancel_left₀ (by positivity)]
  rw [pow_succ' _ 2]
  exact mul_le_mul hC (by nlinarith) (by positivity) hp.le

theorem freeze_cost (K : Type) [Field K] [NumberField K] (A : ℕ)
    (hd : 2 ≤ D) (hk : 2*Module.finrank ℚ K ≤ D) :
    D + 2*Module.finrank ℚ K ≤ D^(freezeCost K A) ∧
    D*D ≤ D^(freezeCost K A) ∧ D^A ≤ D^(freezeCost K A) ∧
    2*D*pieceCount K (D^6) D ≤ D^(freezeCost K A) := by
  let d := Module.finrank ℚ K
  have hD : 0 < D := by omega
  have hsq : D*D ≤ D^(freezeCost K A) := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right hD (by unfold freezeCost; omega)
  refine ⟨(show D+2*d ≤ D*D by change 2*d ≤ D at hk; nlinarith).trans hsq,
    hsq,Nat.pow_le_pow_right hD (Nat.le_add_left _ _),?_⟩
  have hbase : 2 * D^6 ≤ D^7 :=
    (Nat.mul_le_mul_right _ hd).trans_eq (pow_succ' _ 6).symm
  calc
    _ ≤ D * D * ((D^7)^d * D) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hd)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase d))
    _ = D^(7*d+3) := by rw [← pow_mul,pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right hD (Nat.le_add_right _ _)

theorem freeze_surplus {D C O F N W Y T : ℝ} (hd : 0 < D) (hy : 0 < Y)
    (ho : 0 ≤ O) (ht : 0 ≤ T) (hw : 0 ≤ W) (hc : 2*O*C ≤ D)
    (hn : 2*D*N ≤ Y) (hf : F ≤ C*T)
    (h : T/D ≤ N*W + D*(D^3)⁻¹*(O*F)) : T/Y ≤ W := by
  have herr : D*(D^3)⁻¹*(O*F) ≤ T/(2*D) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf ho)
      (by positivity : 0 ≤ D*(D^3)⁻¹)).trans ?_
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hc ht]
  have hmain : T/(2*D) ≤ N*W := by
    rw [show T/D = T/(2*D)+T/(2*D) by ring] at h
    linarith only [h,herr]
  rw [div_le_iff₀ hy,mul_comm]
  rw [div_le_iff₀ (by positivity)] at hmain
  exact hmain.trans ((by ring : N*W*(2*D) = 2*D*N*W).trans_le
    (mul_le_mul_of_nonneg_right hn hw))

end SarnakK.PrimeTransfer
