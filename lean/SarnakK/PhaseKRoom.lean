module

public import SarnakK.PhaseKNoSlope
public import SarnakK.EdgeJointError

/-!
# A single threshold at each marked scale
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



open MarkGraph OrdinaryLaw Filter

theorem packet_room {a b B J₀ : ℕ} (ha : 0 < a) (hb : 1 < b) (v : ℕ) (hv : 0 < v)
    (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D p : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → 0 < p → D^(p*100) ≤ 2^i →
      let T := X/((v*H:ℕ):ℝ)
      let U := (D:ℝ)^p
      0 < v*H ∧ A ≤ U ∧ 128 ≤ U ∧ U^20 ≤ T ∧ T ≤ X ∧
        primeError (2^u) ≤ (U^5)⁻¹ := by
  have he := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_ge_atTop (max A 128)))
  filter_upwards [he,log_volume J₀ 1 hv,eventually_gt_atTop (0:ℝ)] with X hD hx hX
  intro i u H D p w hi hp hpow T U
  have hh : 0 < H := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) w.side_lower)
  have hH := Nat.mul_pos hv hh
  have hd := (hD w D hi).2.2
  have hd' := (le_max_right _ _).trans hd
  have hU : (D:ℝ) ≤ U := le_self_pow₀ (by linarith) hp.ne'
  have h₀ : 1 ≤ U := by linarith
  have hsmall : U^100 ≤ (2:ℝ)^i := by
    unfold U
    rw [← pow_mul]
    exact_mod_cast hpow
  have hlog := hsmall.trans ((le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (by decide : 2 ≠ 0)).trans w.small_upper)
  have hl : 1 ≤ Real.log X := (one_le_pow₀ h₀).trans hlog
  refine ⟨hH,(le_max_left _ _).trans (hd.trans hU),hd'.trans hU,?_,?_,?_⟩
  · exact (pow_le_pow_right₀ h₀ (by decide : 20 ≤ 100)).trans
      (hlog.trans ((le_self_pow₀ hl (by decide : 4*1 ≠ 0)).trans (hx H hh w.side_upper)))
  · exact div_le_self hX.le (by exact_mod_cast hH)
  apply primeError_inv (by positivity)
  rw [← pow_mul]
  push_cast
  exact hlog.trans ((le_self_pow₀ hl (by omega : b ≠ 0)).trans w.large_lower)

theorem normalized_error {U e Y W : ℝ} (hu : 128 ≤ U) (hy : 0 < Y)
    (hw : W ≤ U*Y) (he : 0 ≤ e) (he' : e ≤ (U^5)⁻¹) :
    (1/Y)*(2*(2*e)^2)*W ≤ U⁻¹ := by
  have h : 1 ≤ U := by linarith
  have hu' : 0 < U := by linarith
  calc
    _ ≤ (1/Y)*(2*(2*(U^5)⁻¹)^2)*(U*Y) := by
      apply le_trans (mul_le_mul_of_nonneg_left hw (by positivity))
      gcongr
    _ = 8/U^9 := by field_simp; ring
    _ ≤ U⁻¹ := by
      rw [← one_div,div_le_div_iff₀ (by positivity) hu']
      have hg := pow_le_pow_right₀ h (by decide : 2 ≤ 9)
      nlinarith

end SarnakK.PrimeTransfer.ArchPeriod
