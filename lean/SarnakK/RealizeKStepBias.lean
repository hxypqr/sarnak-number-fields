module

public import SarnakK.RealizeKStepMask

/-!
# A fourth-moment bound for derivative tests with varying phases

The derivative correlations need only be large in modulus. Weighting
each test by the conjugate of its own correlation aligns the phases.
The weights can then be removed from each parallelogram separately.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {G : Type} [AddCommGroup G] [Fintype G] {f : G → ℂ}
  {ν : G → G → ℂ} {H : Finset G} {δ ε : ℝ}

def bias (ν : G → G → ℂ) (p : G × G × G) : ℝ :=
  ‖𝔼 x, parallelogram ν p.1 p.2.1 p.2.2 x‖

theorem bounded_product {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * conj b‖ ≤ 1 := by
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

theorem bias_bound (hν : ∀ h x, ‖ν h x‖ ≤ 1) (p : G × G × G) : bias ν p ≤ 1 :=
  (norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ =>
    bounded_product (bounded_product (hν _ _) (hν _ _)) (bounded_product (hν _ _) (hν _ _)))

theorem bias_weight {c : G → ℂ} (hc : ∀ h, ‖c h‖ ≤ 1) (ν : G → G → ℂ)
    (p : G × G × G) : bias (fun h x => c h * ν h x) p ≤ bias ν p := by
  obtain ⟨d,k,h⟩ := p
  let b := c (h+k+d) * conj (c (h+k)) * conj (c (h+d) * conj (c h))
  have hb : ‖b‖ ≤ 1 := bounded_product (bounded_product (hc _) (hc _))
    (bounded_product (hc _) (hc _))
  have he (x : G) : parallelogram (fun h x => c h * ν h x) d k h x =
      b * parallelogram ν d k h x := by
    simp only [b,parallelogram,difference,map_mul]
    ring
  simp only [bias,he,← Finset.mul_expect,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hb

theorem mean_square_bias (hf : ∀ x, ‖f x‖ ≤ 1) (hν : ∀ h x, ‖ν h x‖ ≤ 1) :
    (𝔼 h, ‖𝔼 x, multiplicativeDiff f h x * ν h x‖^2)^4 ≤ 𝔼 p, bias ν p := by
  let a (h : G) := 𝔼 x, multiplicativeDiff f h x * ν h x
  let c (h : G) := conj (a h)
  have hc (h : G) : ‖c h‖ ≤ 1 := by
    rw [show c h = conj (a h) from rfl,Complex.norm_conj]
    refine (norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun x _ => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hν _ _)).trans (diff_bound hf _ _)
  have he (h : G) : (𝔼 x, multiplicativeDiff f h x * (c h * ν h x)) =
      ((‖a h‖^2:ℝ):ℂ) := by
    simp_rw [mul_comm (c h),← mul_assoc,← Finset.expect_mul]
    change a h * conj (a h) = _
    rw [Complex.mul_conj',Complex.ofReal_pow]
  have he' : (𝔼 h, ((‖a h‖^2:ℝ):ℂ)) = ((𝔼 h, ‖a h‖^2:ℝ):ℂ) := by
    simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast]
  refine le_trans ?_ (Finset.expect_le_expect (fun p _ => bias_weight hc ν p))
  have hs := correlation_bound hf (fun h x => c h * ν h x)
  have hn : 0 ≤ 𝔼 h, ‖a h‖^2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
  simp only [he,he',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] at hs
  simp only [← Finset.univ_product_univ,Finset.expect_product,bias]
  exact hs.trans (Finset.expect_le_expect fun _ _ =>
    Finset.expect_le_expect fun _ _ => norm_average _)

theorem many_biased (hf : ∀ x, ‖f x‖ ≤ 1) (hν : ∀ h x, ‖ν h x‖ ≤ 1)
    (hd : 0 < δ) (he : 0 < ε) (hh : δ * Fintype.card G ≤ (H.card:ℝ))
    (hu : ∀ h ∈ H, ε ≤ ‖𝔼 x, multiplicativeDiff f h x * ν h x‖) :
    (δ*ε^2)^4/2 * Fintype.card (G × G × G) ≤
      ((Finset.univ.filter fun p => (δ*ε^2)^4/2 ≤ bias ν p).card:ℝ) := by
  apply Step.card_large (bias_bound hν) (by positivity)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) (mean_square_bias hf hν)
  have ha : δ ≤ density (H : Set G) := by
    simp [density,Fintype.expect_eq_sum_div_card,le_div_iff₀ (by positivity : 0 < (Fintype.card G:ℝ)),hh]
  exact (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans
    (density_le_average (fun _ => sq_nonneg _) fun h h' => pow_le_pow_left₀ he.le (hu h h') 2)

end SarnakK.Hecke.CoordinateInverse.Derivative
