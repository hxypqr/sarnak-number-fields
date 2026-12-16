module

public import SarnakK.CharBridgeGrowth
public import SarnakK.CharBridgeMellin
public import SarnakK.CharBridgeDecay

/-!
# Shifting the twisted Liouville sum to the line 15/16

The cost is explicit in the number of omitted places, the polynomial
growth parameters and a single iterated radial derivative.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain Complex Set MeasureTheory
open scoped ContDiff

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

theorem Regularized.shift_signed (D : Regularized χ) (H : Hypothesis K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {A X : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hX : 0 < X)
    (hg : ∀ z : ℂ, z.re ∈ Icc (15/16) 2 →
      ‖D.signedSeries S z‖ ≤ A * (1 + |z.im|)^N)
    {r R : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) :
    Summable (sift S (smoothSigned χ f X)) ∧
    ‖∑' J, sift S (smoothSigned χ f X) J‖ ≤
      A * highMellinCost N f * X ^ (15/16 : ℝ) / 2 := by
  have hx : 0 < X := hX
  have ha := mellin_positive_support hr hf.continuous hs
  have hd : Differentiable ℂ (mellin f) := fun z => (ha z).2
  let g := fun z => scaleWeight X (mellin f) z * D.signedSeries S z
  have hdiff (z : ℂ) (hz : 7/8 < z.re) : DifferentiableAt ℂ g z :=
    (scaleWeight_differentiable hx hd z).mul (D.signedSeries_diff H S hz)
  have hb (z : ℂ) (hz : z.re ∈ Icc (15/16) 2) :
      ‖g z‖ ≤ A * highMellinCost N f * X^z.re * (1 + z.im^2)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 1 + z.im^2)]
    unfold g
    rw [norm_mul,scaleWeight,norm_mul,norm_cpow_eq_rpow_re_of_pos hx]
    calc
      _ ≤ X^z.re * ‖mellin f z‖ * (A * (1 + |z.im|)^N) * (1 + z.im^2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hg z hz) (by positivity)) (by positivity)
      _ = A * (‖mellin f z‖ * (1 + |z.im|)^N * (1 + z.im^2)) * X^z.re := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mellin_power hr hf hs N z hz) hA) (by positivity)
  have hcost := mul_nonneg hA (highMellinCost_nonneg N f)
  have hh : ‖∫ y, vertical g 2 y‖ ≤
      A * highMellinCost N f * X ^ (15/16 : ℝ) * Real.pi := by
    rcases le_total 1 X with h | h
    · exact (shift_with_decay (a := 15/16) (b := 2) (by norm_num) (by norm_num)
        hcost h hdiff hb).2.2.2
    have hv (y : ℝ) : ‖vertical g 2 y‖ ≤
        A * highMellinCost N f * X ^ (2:ℝ) * (1 + y ^ 2)⁻¹ := by
      simpa [vertical] using hb (((2 : ℝ) : ℂ) + y * I) (by simp; norm_num)
    refine (integrable_vertical (fun z hz => (hdiff z (by rw [hz]; norm_num)).continuousAt)
      hv).2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hX h (by norm_num)) hcost) Real.pi_pos.le
  have hsum := D.mellin_signed S (a := 2) (by norm_num) hx f (ha _).1
    (mellin_vertical_two hr hf hs) (fun _ _ => hf.continuous.continuousAt)
  refine ⟨hsum.summable,?_⟩
  rw [hsum.tsum_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/(2*Real.pi))]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  have hp := Real.pi_pos
  field_simp

theorem DiskGrowth.smooth_signed {D : Regularized χ} {B T C U : ℝ}
    (hg : DiskGrowth D B T C) (H : Hypothesis K) (hB : 1 ≤ B) (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hU : 0 ≤ U) (hcenter : ∀ c : ℂ, c.re = 2 → -U ≤ Real.log ‖D.f c‖)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {X : ℝ} (hX : 0 < X)
    {r R : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) :
    Summable (sift S (smoothSigned χ f X)) ∧
    ‖∑' J, sift S (smoothSigned χ f X) J‖ ≤
      ((2:ℝ)^S.card * squareMajorant K * inverseCost U * (B * T)^inverseDegree C) *
      highMellinCost (inverseDegree C) f * X ^ (15/16 : ℝ) / 2 := by
  have hb : 0 < B := by linarith
  have ht : 0 < T := by linarith
  have hi := inverseCost_pos U
  have hm := squareMajorant_nonneg K
  refine D.shift_signed H S (by positivity) hX ?_ hr hf hs
  exact fun _ hz => hg.signed_bound H hB hT hC hU hcenter S hz

end SarnakK.Hecke
