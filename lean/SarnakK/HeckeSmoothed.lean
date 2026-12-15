module

public import SarnakK.HeckeMellin
public import SarnakK.PoleBound

/-!
# A smoothed prime ideal power estimate with the pole main term

This uses the zero-free hypothesis through the regularization, local
partial fraction estimates, and a bound for the Mellin transform of
the given compactly supported weight.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open MeasureTheory Filter Set Topology Asymptotics

theorem mellin_positive_support {r R : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : Continuous f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) (s : ℂ) :
    MellinConvergent f s ∧ DifferentiableAt ℂ (mellin f) s := by
  have hi : LocallyIntegrableOn f (Ioi 0) := hf.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have ht : f =O[atTop] (fun x : ℝ => x ^ (-(s.re+1))) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop R] with x hx
    have hz : f x = 0 := Classical.byContradiction fun hn => hx.not_ge (hs x hn).2
    simp [hz]
  have hb : f =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(s.re-1))) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with x hx
    have hz : f x = 0 :=
      Classical.byContradiction fun hn => (show x < r from hx).not_ge (hs x hn).1
    simp [hz]
  exact ⟨mellinConvergent_of_isBigO_rpow hi ht (by linarith) hb (by linarith),
    mellin_differentiableAt_of_isBigO_rpow hi ht (by linarith) hb (by linarith)⟩

def poleMain : Option ℂ → (ℂ → ℂ) → ℂ
  | none, _ => 0
  | some p, v => v p

def shiftCost (B T C : ℝ) : ℝ := 501 * C * (3 + 2 * Real.log (B * T) ^ 2)

private theorem polar_error {P : Option ℂ} (hp : ∀ p, P = some p → p.re = 1)
    {X W : ℝ} (hX : 1 ≤ X) (hW : 0 ≤ W) {w : ℂ → ℂ}
    (hw : Differentiable ℂ w)
    (hw' : ∀ z : ℂ, z.re ∈ Icc sigma₀ 2 → ‖w z‖ * (1 + z.im ^ 2) ^ 2 ≤ W) :
    let v := scaleWeight X w
    let g := fun z => v z * polar P z
    Integrable (vertical g 2) ∧
      ‖(∫ y, vertical g 2 y) - 2 * Real.pi * poleMain P v‖ ≤
        10 * W * X ^ sigma₀ * Real.pi := by
  cases P with
  | none =>
    have hx : 0 < X := by linarith
    have h : 0 ≤ 10 * W * X ^ sigma₀ * Real.pi := by positivity
    simpa [vertical, polar, poleMain] using h
  | some p => exact pole_shift_bound (hp p rfl) hX hW hw hw'

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

theorem Regularized.integral_error (D : Regularized χ)
    {B T C W X : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hW : 0 ≤ W) (hX : 1 ≤ X) (hf : LocalFractions D B T C)
    {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (hw' : ∀ z : ℂ, z.re ∈ Icc sigma₀ 2 → ‖w z‖ * (1 + z.im ^ 2) ^ 2 ≤ W) :
    let v := scaleWeight X w
    ‖(∫ y, vertical (fun z => v z * (-logDeriv D.f z)) 2 y) -
      2 * Real.pi * poleMain D.pole v‖ ≤
        W * (shiftCost B T C + 10) * X ^ sigma₀ * Real.pi := by
  let v := scaleWeight X w
  let g := fun z => v z * polar D.pole z
  let k := D.integrand v
  obtain ⟨_,hk,_,hk'⟩ := D.shift_bound hB hT hC hW hX hf hw hw'
  obtain ⟨hg,hg'⟩ := polar_error D.pole_re hX hW hw hw'
  have he : vertical (fun z => v z * (-logDeriv D.f z)) 2 =
      fun y => vertical g 2 y + vertical k 2 y := by
    funext y
    let z : ℂ := ((2 : ℝ) : ℂ) + y * Complex.I
    have hz : z.re = 2 := by simp [z]
    have hn : D.pole ≠ some z := fun h => by linarith [D.pole_re z h]
    change v z * (-logDeriv D.f z) = v z * polar D.pole z + v z * (-logDeriv D.F z)
    rw [D.split z (by linarith) hn]
    ring
  change ‖(∫ y, vertical (fun z => v z * (-logDeriv D.f z)) 2 y) -
    2 * Real.pi * poleMain D.pole v‖ ≤ _
  rw [he, integral_add (show Integrable (vertical g 2) from hg)
    (show Integrable (vertical k 2) from hk), add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add hg' hk').trans_eq (by unfold shiftCost; ring))

def smoothTerm (χ : HeckeCharacter K) (f : ℝ → ℂ) (X : ℝ) (q : PrimeIndex K) : ℂ :=
  (powerLog q : ℂ) * coeff χ (powerIdeal q) * f ((Ideal.absNorm (powerIdeal q) : ℝ) / X)

theorem Regularized.smoothed (D : Regularized χ)
    {B T C W X : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hW : 0 ≤ W) (hX : 1 ≤ X) (hf : LocalFractions D B T C)
    {r R : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hc : Continuous f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R)
    (hw : ∀ z : ℂ, z.re ∈ Icc sigma₀ 2 → ‖mellin f z‖ * (1 + z.im ^ 2) ^ 2 ≤ W) :
    Summable (smoothTerm χ f X) ∧
    ‖(∑' q, smoothTerm χ f X q) - poleMain D.pole (scaleWeight X (mellin f))‖ ≤
      W * (shiftCost B T C + 10) * X ^ sigma₀ / 2 := by
  have ha := mellin_positive_support hr hc hs
  have hd : Differentiable ℂ (mellin f) := fun z => (ha z).2
  have hi : Complex.VerticalIntegrable (mellin f) 2 := by
    refine (integrable_vertical (g := mellin f) (a := 2) (C := W)
      (fun z _ => (hd z).continuousAt) ?_).1
    intro y
    let z : ℂ := ((2 : ℝ) : ℂ) + y * Complex.I
    have hre : z.re = 2 := by simp [z]
    have him : z.im = y := by simp [z]
    have h := hw z (by rw [hre]; exact ⟨by norm_num [sigma₀], le_rfl⟩)
    rw [him] at h
    change ‖mellin f z‖ ≤ _
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + y ^ 2)]
    exact (mul_le_mul_of_nonneg_left
      (show 1 + y ^ 2 ≤ (1 + y ^ 2) ^ 2 by nlinarith [sq_nonneg (y ^ 2)]) (norm_nonneg _)).trans h
  have hsum := D.mellin_primes (a := 2) (X := X) (by norm_num) (by linarith)
    f (ha _).1 hi (fun x _ => hc.continuousAt)
  refine ⟨hsum.summable,?_⟩
  rw [show (∑' q, smoothTerm χ f X q) = _ from hsum.tsum_eq]
  let v := scaleWeight X (mellin f)
  let m := poleMain D.pole v
  let J := ∫ y, vertical (fun z => v z * (-logDeriv D.f z)) 2 y
  have hp := Real.pi_pos
  have he : (1 / (2 * Real.pi) : ℝ) • J - m =
      (1 / (2 * Real.pi) : ℝ) • (J - 2 * Real.pi * m) := by
    simp only [smul_sub, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hp' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp
  change ‖(1 / (2 * Real.pi) : ℝ) • J - m‖ ≤ _
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  refine (mul_le_mul_of_nonneg_left (D.integral_error hB hT hC hW hX hf hd hw)
    (by positivity : 0 ≤ 1 / (2 * Real.pi))).trans_eq ?_
  field_simp

end SarnakK.Hecke
