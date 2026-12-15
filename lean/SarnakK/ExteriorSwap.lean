module

public import Mathlib

/-!
# Exterior prediction by exchanging two primes

This is the analytic part of the substitution in Vojdanovski's
`Chowla/Law/Omit.lean`. Use the true exterior mean F and an approximation
on a larger window. Divide each left and right divisibility mark by the
sum of the reciprocal norms of the left primes. Thus the sum of the
left marks is close to one, and the sum on the right has bounded
second moment. No independence of a mark and the fitted word is needed.

The change of variables is needed separately for each pair. It can
enlarge the time window and costs at most the norm ratio A. Constructing
the prime pairs and the dilation identity in the law are separate tasks.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ExteriorSwap
open MeasureTheory Filter Topology
open scoped BigOperators

variable {I X Y : Type} [Fintype I]

def clip (u : ℝ) : ℝ := max (-1) (min 1 u)

/-- The transported words b may use different query sets. -/
def predictor (p b : I → X → ℝ) (x : X) : ℝ :=
  clip (∑ i, p i x * b i x)

theorem predictor_bound (p b : I → X → ℝ) (x : X) :
    |predictor p b x| ≤ 1 := by
  unfold predictor clip
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Only the words on active slices have to avoid the hidden signs. -/
theorem predictor_congr {p b : I → X → ℝ} {x x' : X}
    (hp : ∀ i, p i x = p i x') (hb : ∀ i, p i x ≠ 0 → b i x = b i x') :
    predictor p b x = predictor p b x' := by
  unfold predictor
  apply congrArg clip
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hp i]
  by_cases h : p i x = 0
  · simp [h]
  · rw [hb i h]

private theorem clip_nearer {t : ℝ} (ht : |t| ≤ 1) (w : ℝ) :
    |t - clip w| ≤ |t - w| := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  unfold clip
  rcases le_total 1 w with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      abs_of_nonpos (sub_nonpos.mpr hu), abs_of_nonpos (sub_nonpos.mpr (hu.trans h))]
    linarith
  rw [min_eq_right h]
  rcases le_total (-1) w with h' | h'
  · rw [max_eq_right h']
  · rw [max_eq_left h', abs_of_nonneg (sub_nonneg.mpr hl),
      abs_of_nonneg (sub_nonneg.mpr (h'.trans hl))]
    linarith

theorem pointwise_error (F : X → ℝ) (p b : I → X → ℝ) (x : X)
    (hF : |F x| ≤ 1) (hp : ∀ i, 0 ≤ p i x) :
    (F x - predictor p b x) ^ 2 ≤
      2 * (|(∑ i, p i x) - 1| + ∑ i, p i x * |F x - b i x|) := by
  have hdist : |F x - predictor p b x| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add hF (predictor_bound p b x)).trans (by norm_num))
  have hid : F x - ∑ i, p i x * b i x =
      (1 - ∑ i, p i x) * F x + ∑ i, p i x * (F x - b i x) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [← sq_abs, sq]
  refine (mul_le_mul_of_nonneg_right hdist (abs_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  refine (clip_nearer hF (∑ i, p i x * b i x)).trans ?_
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_sub_comm (1 : ℝ)]
    exact mul_le_of_le_one_right (abs_nonneg _) hF
  · refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hp i)]

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- Cauchy with prescribed upper bounds on both L² norms. -/
private theorem pair_bound {μ : Measure X} {a b : X → ℝ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (ia : Integrable (fun x => a x ^ 2) μ)
    (ib : Integrable (fun x => b x ^ 2) μ)
    (iab : Integrable (fun x => a x * b x) μ)
    (ha : (∫ x, a x ^ 2 ∂μ) ≤ u ^ 2)
    (hb : (∫ x, b x ^ 2 ∂μ) ≤ v ^ 2) :
    (∫ x, a x * b x ∂μ) ≤ u * v := by
  have h : ∀ᵐ x ∂μ, 2 * u * v * (a x * b x) ≤ v ^ 2 * a x ^ 2 + u ^ 2 * b x ^ 2 :=
    Eventually.of_forall fun x => by nlinarith only [sq_nonneg (v * a x - u * b x)]
  have ht := integral_mono_ae (iab.const_mul (2 * u * v))
    ((ia.const_mul (v ^ 2)).add (ib.const_mul (u ^ 2))) h
  change (∫ x, 2 * u * v * (a x * b x) ∂μ) ≤
    ∫ x, v ^ 2 * a x ^ 2 + u ^ 2 * b x ^ 2 ∂μ at ht
  rw [integral_const_mul, integral_add (ia.const_mul _) (ib.const_mul _),
    integral_const_mul, integral_const_mul] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * u * v)
  exact ht.trans ((add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg v))
    (mul_le_mul_of_nonneg_left hb (sq_nonneg u))).trans_eq (by ring))

/-- On the larger window e is the absolute error of one fixed cylinder.
The same e must work for every pair, so it factors out of the sum. -/
theorem predictor_error {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y}
    (F : X → ℝ) (p b : I → X → ℝ) (q : I → Y → ℝ) (e : Y → ℝ)
    {δ V L η A : ℝ} (hδ : 0 < δ) (hV : 0 < V) (hL : 0 < L)
    (hη : 0 < η) (hA : 0 ≤ A)
    (hF : ∀ᵐ x ∂μ, |F x| ≤ 1) (hp : ∀ᵐ x ∂μ, ∀ i, 0 ≤ p i x)
    (ig : Integrable (fun x => (F x - predictor p b x) ^ 2) μ)
    (ip : Integrable (fun x => (∑ i, p i x) - 1) μ)
    (ip₂ : Integrable (fun x => ((∑ i, p i x) - 1) ^ 2) μ)
    (iq₂ : Integrable (fun y => (∑ i, q i y) ^ 2) ν)
    (ie₂ : Integrable (fun y => e y ^ 2) ν)
    (ib : ∀ i, Integrable (fun x => p i x * |F x - b i x|) μ)
    (iqe : ∀ i, Integrable (fun y => q i y * e y) ν)
    (hmass : μ.real Set.univ ≤ V ^ 2)
    (hvar : (∫ x, ((∑ i, p i x) - 1) ^ 2 ∂μ) ≤ δ ^ 2)
    (hsecond : (∫ y, (∑ i, q i y) ^ 2 ∂ν) ≤ L ^ 2)
    (hfit : (∫ y, e y ^ 2 ∂ν) ≤ η ^ 2)
    (hswap : ∀ i, (∫ x, p i x * |F x - b i x| ∂μ) ≤ A * ∫ y, q i y * e y ∂ν) :
    (∫ x, (F x - predictor p b x) ^ 2 ∂μ) ≤ 2 * (δ * V + A * (L * η)) := by
  have hleft : (∫ x, |(∑ i, p i x) - 1| ∂μ) ≤ δ * V := by
    have h := pair_bound (μ := μ) (a := fun x => |(∑ i, p i x) - 1|)
      (b := fun _ => 1) hδ hV (by simpa only [sq_abs] using ip₂)
      (integrable_const _) (by simpa only [mul_one] using ip.abs)
      (by simpa only [sq_abs] using hvar)
      (by simpa only [one_pow, integral_const, smul_eq_mul, mul_one] using hmass)
    simpa only [mul_one] using h
  have iR : Integrable (fun y => (∑ i, q i y) * e y) ν := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => iqe i
  have hright : (∫ x, ∑ i, p i x * |F x - b i x| ∂μ) ≤ A * (L * η) := by
    have h := pair_bound (μ := ν) (a := fun y => ∑ i, q i y) (b := e)
      hL hη iq₂ ie₂ iR hsecond hfit
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hA)
    rw [show (fun y => (∑ i, q i y) * e y) = (fun y => ∑ i, q i y * e y) from
      funext fun y => Finset.sum_mul _ _ _]
    rw [integral_finsetSum _ (fun i _ => ib i), integral_finsetSum _ (fun i _ => iqe i),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hswap i
  have iB : Integrable (fun x => ∑ i, p i x * |F x - b i x|) μ :=
    integrable_finsetSum _ fun i _ => ib i
  have htop : ∀ᵐ x ∂μ, (F x - predictor p b x) ^ 2 ≤
      2 * (|(∑ i, p i x) - 1| + ∑ i, p i x * |F x - b i x|) := by
    filter_upwards [hF, hp] with x hf hpx
    exact pointwise_error F p b x hf hpx
  have hu := integral_mono_ae ig ((ip.abs.add iB).const_mul 2) htop
  change (∫ x, (F x - predictor p b x) ^ 2 ∂μ) ≤
    ∫ x, 2 * (|(∑ i, p i x) - 1| + ∑ i, p i x * |F x - b i x|) ∂μ at hu
  rw [integral_const_mul, integral_add ip.abs iB] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (add_le_add hleft hright) (by norm_num))

end SarnakK.ExteriorSwap
