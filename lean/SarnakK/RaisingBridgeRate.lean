module

public import SarnakK.HeckeBridgeAnnulus

/-!
# Effective relative errors for the harmonic grid

The grid may be chosen with error at most a fixed constant divided
by its radius in mesh units. In particular its precision is allowed
to vary with the norm of the largest prime.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw

theorem small_power_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (d : ℕ) :
    (1+r)^d ≤ 1+3^d*r := by
  induction d with
  | zero => simp [hr]
  | succ d ih =>
    have h₀ : r ≤ 3^d*r := le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num))
    have h₁ : 3^d*r*r ≤ 3^d*r := mul_le_of_le_one_right (by positivity) hr'
    rw [pow_succ,pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (by linarith only [h₀,h₁])

theorem grid_at_rate (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ Y : ℝ in atTop, ∀ h : ℕ, 0 < h →
      AnnulusGrid e L Y h C (M/Y) := by
  obtain ⟨C,hC,hg⟩ := annulus_grid e hL
  obtain ⟨B,hB,hcap⟩ := cube_embedding_cap e
  have hl := zero_lt_one.trans hL
  let b := 4*L*B
  have hb : 0 < b := by unfold b; positivity
  refine ⟨C,3^dK*b,hC,by positivity,?_⟩
  filter_upwards [hg 1 zero_lt_one,eventually_ge_atTop b] with Y hY hY'
  intro h hh
  have hy := hb.trans_le hY'
  have hr : 0 < b/Y := by positivity
  have hr' := (div_le_one hy).mpr hY'
  have hd : 0 < 3^dK*b/Y := by positivity
  refine { hY h hh with error := hd.le, variation := ?_ }
  intro y v
  have hm : (Y/(2*L))^dK ≤ OrdinaryLaw.mass y.val := (annular_mass (by positivity) hy y.property).1
  have hp : 0 < OrdinaryLaw.mass ((h : 𝓞 K)*y.val) := by
    rw [mass_mul]
    exact mul_pos (mass_pos (Nat.cast_ne_zero.mpr hh.ne')) (lt_of_lt_of_le (by positivity) hm)
  refine mass_inv_close hp hd hr hr' ?_ ?_
  · rw [mul_div_assoc (3^dK) b Y]
    exact small_power_bound hr.le hr' _
  intro φ
  rw [radial_shift]
  refine (hcap h _ v.property φ).trans ?_
  have hw : B = (b/Y)/2 * (Y/(2*L)) := by unfold b; field_simp; norm_num
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_right (hw.trans_le (mul_le_mul_of_nonneg_left
    (mem_annulus.mp y.property φ).1 (by positivity))) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

end SarnakK.PrimeTransfer
