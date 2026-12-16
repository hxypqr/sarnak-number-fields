module

public import SarnakK.DetectKFamily

/-! # Isolating the linear phase under a common-period translation -/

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

theorem Rational.period (h : Rational q f) (hq : 0 < q) (x y : 𝓞 K) :
    ∃ n : ℤ, f (x+q • y) - f x = n := by
  have hm : reduceMod K q (q:𝓞 K) = 0 := class_prime (q:𝓞 K)
  have he : reduceMod K q (x+q • y) = reduceMod K q x := by
    rw [nsmul_eq_mul,map_add,map_mul,hm,zero_mul,add_zero]
  obtain ⟨a,b,ha,hb,n,hn⟩ := h he
  refine ⟨n,mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne' : (q:ℝ) ≠ 0) ?_⟩
  rw [mul_sub,ha,hb,← Int.cast_sub,hn,Int.cast_mul,Int.cast_natCast]

theorem linear_add (hf : Form e 1 f) (x y : 𝓞 K) : f (x+y) = f x + f y := by
  obtain ⟨M,hM⟩ := hf.multilinear
  have h (z : 𝓞 K) :
      Function.update (fun _ : Fin 1 => (0:𝓞 K)) 0 z = fun _ => z := by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  rw [hM,hM,hM]
  simpa only [h] using M.map_update_add (fun _ => 0) 0 x y

theorem upper_diff (hf : (Terms.monomials e (d+1)).Spans f)
    {R : 𝓞 K → ℝ} (hr : Rational q R) (hq : 0 < q) (x y : 𝓞 K) :
    ∃ n : ℤ, f (x+q • y) =
      (q:ℝ)*part (d+1) 1 f y + f x + n + ((upper d f-R) (x+q • y)-(upper d f-R) x) := by
  obtain ⟨n,hn⟩ := hr.period hq x y
  refine ⟨n,?_⟩
  rw [upper_eq hf (x+_),upper_eq hf x,linear_add (part_form hf 1),
    (part_form hf 1).2 y q,pow_one,(part_form hf 0).constant (x+_),
    (part_form hf 0).constant x,Pi.sub_apply,Pi.sub_apply,← hn]
  ring

theorem phase_lip (x : ℝ) : ‖fourier 1 (x:𝕋) - 1‖ ≤ 8 * |x| := by
  rw [fourier_coe_apply,show
    2 * (Real.pi:ℂ) * Complex.I * ((1:ℤ):ℂ) * x / ((1:ℝ):ℂ) =
      Complex.I * ((2*Real.pi*x:ℝ):ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_two,
    show 2*Real.pi*x/2 = Real.pi*x by ring]
  have h : |Real.sin (Real.pi*x)| ≤ |Real.pi*x| := Real.abs_sin_le_abs
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg x)]

theorem phase_diff {u v a z : ℝ} {n : ℤ} (he : u = a+v+n+z) :
    ‖fourier 1 (u:𝕋) - fourier 1 (a:𝕋) * fourier 1 (v:𝕋)‖ ≤ 8 * |z| := by
  have hn : ((n:ℝ):𝕋) = 0 := (coe_eq_zero_iff _).mpr ⟨n,by rw [zsmul_eq_mul,mul_one]⟩
  rw [he,coe_add,coe_add,hn,add_zero,coe_add,fourier_arg_add,fourier_arg_add,← mul_sub_one,
    norm_mul,norm_mul,fourier_apply,fourier_apply,Circle.norm_coe,Circle.norm_coe,one_mul,one_mul]
  exact phase_lip z

end SarnakK.PrimeTransfer.MarkWave.Weyl
