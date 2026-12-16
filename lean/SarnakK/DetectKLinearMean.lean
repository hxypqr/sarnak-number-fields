module

public import SarnakK.DetectKLinearShift

/-! # Recovering the linear phase from the mean over the cube -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

open Lifting Lifting.Interpolation
variable {L j d B q : ℕ} {f : 𝓞 K → ℝ}


open AddCircle Vertical
variable {M T C : ℕ} {x y : 𝓞 K}

theorem grid_norm (e : Coordinates K) (z : Fin dK → Fin L) :
    ‖rawTime e (e.symm (gridPoint z))‖ ≤ L := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  change ‖(e (e.symm (gridPoint z)) i:ℝ)‖ ≤ _
  rw [e.apply_symm_apply,gridPoint,Real.norm_eq_abs]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (show 1 + (z i).val ≤ L by omega)

theorem Regular.step {S : 𝓞 K → ℝ} (hs : Regular e L B S) (hL : 0 < L)
    (hx : ‖rawTime e x‖ ≤ L) (hy : ‖rawTime e y‖ ≤ T) (hT : q*T ≤ L) :
    |S (x+q • y)-S x| ≤ B*(q:ℝ)*T/L := by
  have hq : ‖rawTime e (q • y)‖ ≤ (q:ℝ)*T := by
    rw [map_nsmul]
    exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hxy : ‖rawTime e (x+q • y)‖ ≤ 2*L := by
    rw [map_add,two_mul]
    exact (norm_add_le _ _).trans (add_le_add hx (hq.trans (by exact_mod_cast hT)))
  have h := hs _ x hxy (hx.trans (by linarith))
  rw [map_add,add_sub_cancel_left] at h
  rw [le_div_iff₀ (by positivity),mul_comm _ (L:ℝ),mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hq (by positivity))

theorem mean_shift (hf : (Terms.monomials e (d+1)).Spans f)
    {R : 𝓞 K → ℝ} (hr : Rational q R) (hq : 0 < q)
    (hs : Regular e L B (upper d f-R)) (hL : 0 < L)
    (hy : ‖rawTime e y‖ ≤ T) (hT : q*T ≤ L) :
    ‖mean e L (fun t => wave f (t+q • y)) -
      fourier 1 (((q:ℝ)*part (d+1) 1 f y:ℝ) : 𝕋) * mean e L (wave f)‖ ≤
        8*((B:ℝ)*q*T/L) := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  rw [mean,mean,Finset.mul_expect,← Finset.expect_sub_distrib]
  apply Periodic.avg_norm
  intro z
  obtain ⟨n,hn⟩ := upper_diff hf hr hq (e.symm (gridPoint z)) y
  exact (phase_diff hn).trans (mul_le_mul_of_nonneg_left
    (hs.step hL (grid_norm e z) hy hT) (by positivity))

theorem near_of_mean (hM : 0 < M) {a ε : ℝ} (hm : Large e L M f)
    (h : ‖fourier 1 (a:𝕋)*mean e L (wave f)-mean e L (wave f)‖ ≤ ε) :
    Near a (ε*M) := by
  rw [← sub_one_mul,norm_mul] at h
  have ha : ‖(a:𝕋)‖ * (M:ℝ)⁻¹ ≤ ε :=
    (mul_le_mul (circle_norm_le _) hm (by positivity) (norm_nonneg _)).trans h
  obtain ⟨t,he,he',_⟩ := circle_representative (a:𝕋)
  have hu : ((a-t:ℝ):𝕋) = 0 := by rw [coe_sub,he,sub_self]
  obtain ⟨n,hn⟩ := (coe_eq_zero_iff _).mp hu
  rw [zsmul_eq_mul,mul_one] at hn
  refine ⟨n,?_⟩
  rw [show a-n = t by linarith only [hn],he']
  rwa [← div_eq_mul_inv,div_le_iff₀ (by positivity)] at ha

end SarnakK.PrimeTransfer.MarkWave.Weyl
