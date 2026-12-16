module

public import SarnakK.PlaneKTorus
public import SarnakK.MixedKSlab

/-!
# Detecting large logarithmic frequencies by moving along one coordinate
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

theorem log_expCoord {u : J → ℝ} (hu : ‖u‖ ≤ 1) :
    logCoord (expCoord K u) = u := by
  funext i
  obtain ⟨v,rfl⟩ := (coordEquiv K).symm.surjective i
  rcases v with v|v
  · rw [← rayIndex,logCoord_ray]
    rcases v.isReal_or_isComplex with hr|hc
    · rw [normAtPlace_apply_of_isReal hr,expCoord_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _),Real.log_exp]
    rw [normAtPlace_apply_of_isComplex hc,expCoord_complex,Complex.norm_exp,
      Real.log_exp]
    simp
  rw [← angleIndex,logCoord_angle,expCoord_complex]
  have h := (norm_le_pi_norm u (angleIndex v)).trans hu
  rw [Real.norm_eq_abs,abs_le] at h
  rw [← Complex.log_im,Complex.log_exp] <;> simp <;> linarith [Real.pi_gt_three]

theorem expCoord_dist {u : J → ℝ} (hu : ‖u‖ ≤ 1/2) :
    ‖(expCoord K u).val - 1‖ ≤ 4*‖u‖ := by
  rw [Prod.norm_def,max_le_iff]
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change ‖(expCoord K u).val.1 i - 1‖ ≤ _
    rw [expCoord_real,Real.norm_eq_abs]
    have h := norm_le_pi_norm u (rayIndex i.val)
    rw [Real.norm_eq_abs] at h
    exact (Real.abs_exp_sub_one_le (by linarith : |u (rayIndex i.val)| ≤ 1)).trans
      (by linarith [norm_nonneg u])
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖(expCoord K u).val.2 i - 1‖ ≤ _
  rw [expCoord_complex]
  have he : ‖(u (rayIndex i.val):ℂ) + (u (angleIndex i):ℂ)*Complex.I‖ ≤ 2*‖u‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,two_mul]
    exact add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)
  exact (Complex.norm_exp_sub_one_le (he.trans (by linarith))).trans (by linarith)

variable {R : ArchPeriod K} {χ : R.Torus →ₜ* Circle} {a : Fin (Module.finrank ℚ K) → ℝ} {δ ρ : ℝ}

def HasRow (χ : R.Torus →ₜ* Circle) (a : J → ℝ) : Prop :=
  ∀ x, χ (R.project x) = Circle.exp (pair a (logCoord x))

theorem HasRow.calm (h : HasRow χ a) (hδ : δ ≤ 1/2)
    (ha : (dK:ℝ) * (‖a‖ * (2*δ)) ≤ 1/4) : R.Calm δ χ := by
  rintro _ ⟨x,hx,rfl⟩
  change ‖x.val-1‖ < δ at hx
  have hu : ∀ j, |a j| ≤ ‖a‖ := fun j => by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm a j
  have hc := chart_wave_diff (K:=K) (W:=a) (norm_nonneg a) hu (hx.le.trans hδ)
    (y:=1) (by simp)
  simp only [logCoord_one,mul_zero,Finset.sum_const_zero,Circle.exp_zero,Circle.coe_one,
    Units.val_one] at hc
  rw [h]
  exact hc.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx.le (by norm_num)) (norm_nonneg a)) (Nat.cast_nonneg dK)).trans ha)

theorem HasRow.fast (h : HasRow χ a) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2)
    (ha : 16/ρ < ‖a‖) : R.Fast ρ χ := by
  have hex : ∃ j, 16/ρ < |a j| := by
    by_contra! hle
    apply ha.not_ge
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j => by
      simpa only [Real.norm_eq_abs] using hle j)
  obtain ⟨j,hj⟩ := hex
  have hp : 0 < |a j| := lt_trans (by positivity) hj
  let u : J → ℝ := Pi.single j (Real.pi / a j)
  have hu : ‖u‖ < ρ/4 := by
    rw [show ‖u‖ = ‖Real.pi / a j‖ by unfold u; rw [Pi.norm_single],Real.norm_eq_abs,abs_div,
      abs_of_pos Real.pi_pos,div_lt_iff₀ hp]
    linarith only [Real.pi_lt_four,(div_lt_iff₀ hρ).mp hj]
  refine ⟨_,⟨expCoord K u,(expCoord_dist (by linarith : ‖u‖ ≤ 1/2)).trans_lt
    (by linarith : 4*‖u‖ < ρ),rfl⟩,?_⟩
  have he : pair a u = Real.pi := by
    unfold pair
    rw [Finset.sum_eq_single j]
    · simp [u,mul_div_cancel₀ _ (abs_pos.mp hp)]
    · intro i _ hi
      simp [u,hi]
    · simp
  rw [h,log_expCoord (by linarith : ‖u‖ ≤ 1),he,Circle.coe_exp,Complex.exp_pi_mul_I,
    show (-1:ℂ) - 1 = -2 by norm_num,norm_neg]
  norm_num

end SarnakK.PrimeTransfer.ArchPeriod
