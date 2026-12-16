module

public import SarnakK.PlaneKIntegrate
public import SarnakK.TimedBalance

/-!
# The inverse of the logarithmic chart on a family of short windows
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open Filter MarkGraph OrdinaryLaw

theorem expValue_logCoord {x : Vˣ} (hx : ‖x.val-1‖ ≤ 1/2) :
    expValue K (logCoord x) = x.val := by
  apply Prod.ext
  · funext i
    have h := ((norm_le_pi_norm (x.val-1).1 i).trans (norm_fst_le _)).trans hx
    change ‖x.val.1 i - 1‖ ≤ 1/2 at h
    rw [Real.norm_eq_abs,abs_le] at h
    have hi : 0 < x.val.1 i := by linarith
    change Real.exp (logCoord x (rayIndex i.val)) = _
    rw [logCoord_ray,Real.exp_log (unitPlace_pos _ _),normAtPlace_apply_of_isReal i.property,
      Real.norm_eq_abs,abs_of_pos hi]
  funext i
  change (expCoord K _).val.2 i = _
  rw [expCoord_complex,logCoord_ray,logCoord_angle,Complex.exp_add,← Complex.ofReal_exp,
    Real.exp_log (unitPlace_pos _ _),normAtPlace_apply_of_isComplex i.property,
    Complex.norm_mul_exp_arg_mul_I]

def chartTime (e : Coordinates K) (z : 𝓞 K) (Y : ℝ) (u : J → ℝ) : J → ℝ :=
  (arch_time_coordinates e).choose (arch K z * expValue K (Y⁻¹ • u))

def ChartInverse (e : Coordinates K) (z : 𝓞 K) (I : Set (𝓞 K)) (Y : ℝ) : Prop :=
  ∀ n ∈ I, chartTime e z Y (scaledLog Y z n) = rawTime e n

theorem chartTime_inverse (e : Coordinates K) {z n : 𝓞 K} {Y : ℝ}
    (hY : Y ≠ 0) (hz : z ≠ 0) (hn : n ≠ 0) (hh : ‖(atCentre z n).val-1‖ ≤ 1/2) :
    chartTime e z Y (scaledLog Y z n) = rawTime e n := by
  rw [chartTime,scaledLog,inv_smul_smul₀ hY,expValue_logCoord hh,
    ← embedUnit_val hz,← Units.val_mul,atCentre,mul_inv_cancel_left,embedUnit_val hn]
  exact (arch_time_coordinates e).choose_spec _

theorem chart_inverse_windows (e : Coordinates K) {L β : ℝ} (hL : 1 < L) (hβ : 0 < β)
    (B j : ℕ) : ∀ᶠ X : ℝ in atTop,
      ∀ {a b i u h : ℕ}, MarkedWindow a b B j i u h X →
      ∀ {ι : Type} {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)} {c : ℝ} {k : ℕ},
        CutWindows e x I L X h β c k →
      ∀ {Y : ℝ}, Y ≠ 0 → ∀ i, ChartInverse e (x i) (I i) Y := by
  obtain ⟨δ,hδ,_,hc⟩ := centre_ball e hL hβ
  filter_upwards [log_room δ⁻¹ j,eventually_gt_atTop (0:ℝ)] with X hr hx
  intro a b i u h w ι x I c k hw Y hY i' n hn
  have hh : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) w.side_lower
  have hs : (h:ℝ) ≤ δ * X := (inv_mul_le_iff₀ hδ).mp
    ((le_div_iff₀ hh).mp (hr _ hh w.side_upper))
  obtain ⟨h₁,h₂⟩ := hc hx hh hs _ (hw.centre i') n (hw.sites i' n hn)
  exact chartTime_inverse e hY (band_point_ne (zero_lt_one.trans hL) hx (hw.centre i')) h₁ h₂

end SarnakK.PrimeTransfer.ArchPeriod
