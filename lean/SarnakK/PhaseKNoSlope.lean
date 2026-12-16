module

public import SarnakK.PhaseKScale
public import SarnakK.EdgeJointError

/-!
# Quantitative exclusion of displacement slopes in one packet graph
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

variable {R : ArchPeriod K} {χ : R.Torus →ₜ* Circle}
  {a u : Fin (Module.finrank ℚ K) → ℝ} {δ ρ Y C W ε η T B L : ℝ} {P : ℕ}
  {Z Q : Finset (𝓞 K)} {E F : Arcs Z Q}

variable {Δ : ((↥Z × ↥Q) × (↥Z × ↥Q)) → Fin (Module.finrank ℚ K) → ℝ}

open Flatten


set_option maxHeartbeats 1000000 in
theorem JointPackets.noSlope {U j : ℕ} {X v e : ℝ}
    (hp : R.JointPackets E Y C W e X v j) (hd : R.Displaced E Δ T B)
    (hu : 128 ≤ (U:ℝ)) (ht : (U:ℝ)^20 ≤ T) (hx : T ≤ X) (hj : 2 ≤ j)
    (hr : R.rounding ≤ U) (hk : (dK:ℝ) ≤ U)
    (hb : 0 ≤ B) (hb' : B ≤ U)
    (hv : 0 ≤ v) (hv' : v ≤ U*T) (he : 0 ≤ e) (he' : e ≤ ((U:ℝ)^5)⁻¹)
    (hy : 0 < Y) (hq : 0 < (Q.card:ℝ))
    (hc : C ≤ U) (hz : (Z.card:ℝ) ≤ U*Y) (hw : 0 ≤ W) (hw' : W ≤ U*Y) :
    NoSlope E Δ Y Q.card (U:ℝ)⁻¹ ((U:ℝ)^16) := by
  have h : 1 ≤ (U:ℝ) := by linarith
  have h₀ : 0 < (U:ℝ) := by linarith
  have hT := (one_le_pow₀ h (n:=20)).trans ht
  have ht' : 0 < T := by linarith
  have hX := ht'.trans_le hx
  let ρ := (T*(U:ℝ)^6)⁻¹
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ 1/2 := by
    rw [show ρ = 1/(T*(U:ℝ)^6) from (one_div _).symm]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (show 2 ≤ (U:ℝ) by linarith).trans ((le_self_pow₀ h (by decide : 6 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hT))
  have hδ : (X^j)⁻¹ ≤ (T*(U:ℝ)^20)⁻¹ := by
    apply inv_anti₀ (by positivity)
    apply le_trans _ (pow_le_pow_right₀ (hT.trans hx) hj)
    rw [sq]
    exact mul_le_mul hx (ht.trans hx) (by positivity) hX.le
  have hδ' : (X^j)⁻¹ ≤ ρ := hδ.trans (inv_anti₀ (by positivity : 0 < T*(U:ℝ)^6)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide : 6 ≤ 20)) ht'.le))
  have herr : v*ρ + 3*e ≤ 4/(U:ℝ)^5 := by
    calc
      _ ≤ (U:ℝ)*T*ρ + 3*((U:ℝ)^5)⁻¹ := by gcongr
      _ = _ := by unfold ρ; field_simp; ring
  have hpp : 0 < U^6 := pow_pos (Nat.cast_pos.mp h₀) _
  rw [show (U:ℝ)^16 = (U:ℝ)^8/((U:ℝ)^8)⁻¹ by rw [div_inv_eq_mul,← pow_add]]
  apply hd.noSlope (hp.2 ρ hδ' hρ') (by positivity) (hδ'.trans hρ') hρ hρ' ht' hpp
    (by positivity) (by positivity) _ (PacketScale.lower hu ht hr) _ hy hq
  · rw [Nat.cast_pow]
    exact PacketScale.density hu hy hc (Nat.cast_nonneg _) hz hw hw' (by positivity) herr
  · rw [Nat.cast_pow]
    exact PacketScale.upper hu ht R.rounding_pos.le hr hk (by positivity) hδ
  · rw [Nat.cast_pow]
    exact PacketScale.accuracy hu ht R.rounding_pos.le hr hk hb hb'

end SarnakK.PrimeTransfer.ArchPeriod
