module

public import SarnakK.RowSignClean

/-!
# Simultaneous determinant, column and rounding bounds for a terminal walk
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open Filter NumberField PrimeTransfer Hecke ColourMatrix OrbitOrders
open scoped Classical BigOperators


theorem rounding {U Δ H B v : ℝ} {k : ℕ}
    (hU : 3 ≤ U) (hd : 0 ≤ Δ) (hd' : Δ ≤ U) (hH : H ≤ U)
    (hb : 0 ≤ B) (hb' : B ≤ U) (hv : v ≤ U) (hk : U^5 < 2^k) :
    Δ^2 * ((2⁻¹:ℝ)^k * (H + B*v + B*v)) < 1 := by
  have hu : 1 ≤ U := by linarith
  have h₁ : B*v ≤ U^2 := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left hv hb).trans (mul_le_mul_of_nonneg_right hb' (by positivity))
  have h₂ : H + B*v + B*v ≤ U^3 := by
    have hc : U ≤ U^2 := le_self_pow₀ hu (by decide)
    linarith only [hc,hH,h₁,mul_le_mul_of_nonneg_right hU (sq_nonneg U)]
  rw [inv_pow,mul_left_comm,inv_mul_lt_iff₀ (by positivity : 0 < (2:ℝ)^k),mul_one]
  apply lt_of_le_of_lt _ hk
  calc
    _ ≤ Δ^2*U^3 := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ ≤ U^2*U^3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hd' _) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem walk_budget {r R ℓ k : ℕ} {B E T : ℝ}
    (ht : 3 ≤ T) (hr : r ≤ R) (h₁ : (r:ℝ) ≤ T) (h₂ : (r.factorial:ℝ) ≤ T)
    (hℓ : ((ℓ+ℓ:ℕ):ℝ) ≤ T) (hb : 0 ≤ B) (hb' : B ≤ T)
    (he : 0 ≤ E) (he' : E ≤ T) (hB : B^(ℓ+ℓ) ≤ T)
    (hk : (T^(2*R+5))^5 < 2^k) :
    Budget r ℓ k B (T^(2*R+5)) (T^(2*R+5)) E := by
  let Y := 2*B^(ℓ+ℓ)
  let H := B^(ℓ+ℓ)*E
  have hh : 1 ≤ T := by linarith
  have hl : T ≤ T^(2*R+5) := le_self_pow₀ hh (by omega)
  have hy : Y ≤ T^2 := by
    rw [sq]
    exact mul_le_mul (by linarith : 2 ≤ T) hB (by positivity) (by positivity)
  have hH : H ≤ T^2 := by
    rw [sq]
    exact mul_le_mul hB he' he (by positivity)
  have hp : Y^r ≤ T^(2*R) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by unfold Y; positivity) hy _).trans
      (pow_le_pow_right₀ (one_le_pow₀ hh) hr)
  have hΔ : detCost r Y ≤ T^(2*R+5) := by
    calc
      _ ≤ T*T^(2*R) := mul_le_mul h₂ hp (by unfold Y; positivity) (by positivity)
      _ = T^(2*R+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := pow_le_pow_right₀ hh (by omega)
  have hv : columnCost r ℓ Y H ≤ T^(2*R+5) := by
    calc
      _ ≤ T*T*T^(2*R)*(T*T^2) := mul_le_mul
        (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) hp
          (by unfold Y; positivity) (by positivity))
        (mul_le_mul hℓ hH (by unfold H; positivity) (by positivity))
        (by unfold H; positivity) (by positivity)
      _ = _ := by rw [pow_add]; ring
  exact ⟨hΔ,hv,rounding (ht.trans hl) (by unfold detCost; positivity) hΔ
    (hH.trans (pow_le_pow_right₀ hh (by omega))) hb (hb'.trans hl) hv hk⟩

end SarnakK.SimLift
