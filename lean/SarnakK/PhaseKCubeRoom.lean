module

public import SarnakK.PhaseKScalarEdges

/-!
# Cube-size and comparison-window inequalities on the marked scales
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

open OrdinaryLaw Filter MarkGraph Flatten

theorem cube_room {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    (k : ℕ) {L : ℝ} (hL : 0 < L) (R : ℝ) (P : ℕ → Prop) (hp : ∀ᶠ D in atTop, P D) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D : ℕ},
      MarkedWindow a b B J₀ i u H X → i+1 ≤ D → D^k ≤ 2^i →
      P D ∧ 2^u ≤ H ∧ (D:ℝ)^k ≤ H/((2^u:ℕ):ℝ) ∧
      R*((v*H:ℕ):ℝ) ≤ X/(2*(2*L)) := by
  have h₀ := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0) hp
  filter_upwards [h₀,log_volume J₀ 1 hv,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (R*(2*(2*L))))]
    with X hx hlog hbig
  intro i u H D w hi hd
  have h₁ : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have h₂ := (le_self_pow₀ h₁ (by decide : 2 ≠ 0)).trans w.small_upper
  have h₃ := h₁.trans h₂
  have h₄ := (le_self_pow₀ h₃ (by omega : b ≠ 0)).trans w.large_lower
  have h₅ := h₃.trans h₄
  have h₆ := (le_self_pow₀ h₅ (by decide : 20 ≠ 0)).trans w.side_lower
  have hH : 0 < H := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) w.side_lower)
  refine ⟨(hx w D hi).2.2,by exact_mod_cast h₆,?_,?_⟩
  · have hd' : (D:ℝ)^k ≤ (2:ℝ)^u := (le_trans (by exact_mod_cast hd : (D:ℝ)^k ≤ 2^i) h₂).trans h₄
    rw [le_div_iff₀ (by positivity)]
    push_cast
    exact (mul_le_mul_of_nonneg_right hd' (by positivity)).trans
      (by rw [← sq]; exact (pow_le_pow_right₀ h₅ (by decide : 2 ≤ 20)).trans w.side_lower)
  · have hh := hbig.trans ((le_self_pow₀ h₃ (by decide : 4*1 ≠ 0)).trans
      (hlog H hH w.side_upper))
    rw [le_div_iff₀ (by positivity)] at hh ⊢
    convert hh using 1
    ring

end SarnakK.PrimeTransfer.ArchPeriod
