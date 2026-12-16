module

public import SarnakK.RaisingBridgeWords

/-!
# Uniform pairing on the interior of a sampled block

The real pairing on complex words agrees with the numerator of the
harmonic pairing and commutes with real weighted averages in both
entries. The dominating functions may vanish off the residue row.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D]

def coordCross (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

def blockCross (a b : V → ℂ) : ℝ :=
  (∑ v, coordCross (a v) (b v)) / Fintype.card V

theorem coordCross_abs (a b : ℂ) : |coordCross a b| ≤ ‖a‖ * ‖b‖ := by
  have h := Complex.abs_re_le_norm (a * star b)
  rw [norm_mul,norm_star] at h
  simpa [coordCross,Complex.mul_re,Complex.star_def] using h

theorem coordCross_self (a : ℂ) : coordCross a a = ‖a‖ ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  rfl

theorem blockCross_comm (a b : V → ℂ) : blockCross a b = blockCross b a := by
  simp only [blockCross,coordCross,mul_comm (a _).re,mul_comm (a _).im]

theorem blockCross_left (w : D → ℝ) (a : D → V → ℂ) (b : V → ℂ) :
    blockCross (∑ d, w d • a d) b = ∑ d, w d * blockCross (a d) b := by
  simp only [blockCross,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset D))]
  refine congrArg (· / _) (Finset.sum_congr rfl fun v _ => ?_)
  simp only [coordCross,Finset.sum_apply,Complex.re_sum,Complex.im_sum,Pi.smul_apply,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,Finset.sum_mul,mul_add,
    Finset.sum_add_distrib,mul_assoc]

theorem blockCross_right (w : D → ℝ) (a : V → ℂ) (b : D → V → ℂ) :
    blockCross a (∑ d, w d • b d) = ∑ d, w d * blockCross a (b d) := by
  rw [blockCross_comm,blockCross_left]
  exact Finset.sum_congr rfl fun d _ => congrArg (w d * ·) (blockCross_comm _ _)

theorem blockCross_abs (a b : V → ℂ) (f : V → ℝ)
    (h : ∀ v, ‖a v‖ * ‖b v‖ ≤ f v) :
    |blockCross a b| ≤ (∑ v, f v) / Fintype.card V := by
  rw [blockCross,abs_div,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ Fintype.card V)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun v _ => (coordCross_abs _ _).trans (h v))

variable {R L : D → Type} [∀ d, Fintype (R d)] {H A C : ℝ}
    (W : RowWords V R L H)

omit [Fintype D] in
theorem RowWords.single_bound [Nonempty V] (hc : BlockCounts W.q A C)
    (b : V → ℂ) (hb : ∀ v, ‖b v‖ ≤ H) (d : D) (u : R d × L d) :
    |blockCross (W.word d u) b| ≤ H^2 * C := by
  refine le_trans (blockCross_abs _ _ (fun v => H^2 * rowMark W.q d u.1 v) ?_) ?_
  · intro v
    refine le_trans (mul_le_mul (W.word_bound d u v) (hb v) (norm_nonneg _)
      ((norm_nonneg _).trans (W.word_bound d u v))) (le_of_eq ?_)
    ring
  · rw [← Finset.mul_sum,rowMark_sum,div_le_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc.single d u.1) (sq_nonneg H)

omit [Fintype D] in
theorem RowWords.pair_bound (d j : D) (u : R d × L d) (v : R j × L j) :
    |if d = j then 0 else blockCross (W.word d u) (W.word j v)| ≤
      H^2 * blockOverlap W.q d j u.1 v.1 := by
  by_cases h : d = j
  · simp [blockOverlap,h]
  rw [ite_eq_right h,blockOverlap,ite_eq_right h,← mul_div_assoc,Finset.mul_sum]
  refine blockCross_abs _ _ _ fun t => ?_
  refine le_trans (mul_le_mul (W.word_bound d u t) (W.word_bound j v t)
    (norm_nonneg _) ((norm_nonneg _).trans (W.word_bound d u t))) (le_of_eq ?_)
  ring

end SarnakK.PrimeTransfer
