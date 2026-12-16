module

public import SarnakK.BoundedDifferences

/-!
# Adaptive bounded differences after clipping

The unbounded statistic is centred exactly. A common L¹ clipping
error suffices for every record. Its contribution is paid twice,
once for the observed value and once for the centring correction.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.Ordered
open scoped Classical BigOperators

variable {V I D : Type} [Fintype V] [Fintype I] [DecidableEq I] [Fintype D] [Nonempty D]
    {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
    {c t E : ℝ}

def noise (n d : ℕ) (c t : ℝ) : ℝ :=
  (Real.log (2 * (d:ℝ)) + (n:ℝ)*(t*c)^2)/t

def testMean (x f : V → ℝ) := 𝔼 v, (x v-1)*f v

theorem abs_mean (f : V → ℝ) : |𝔼 v, f v| ≤ 𝔼 v, |f v| := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem mean_change (x y f : V → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    |testMean x f - testMean y f| ≤ 𝔼 v, |x v-y v| := by
  rw [testMean,testMean,← Finset.expect_sub_distrib]
  refine (abs_mean _).trans (Finset.expect_le_expect fun v _ => ?_)
  rw [← sub_mul,sub_sub_sub_cancel_right,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf v)

theorem real_deletion (x y : (∀ i, Z i) → V → ℝ)
    (hx : ∀ v, (𝔼 z, x z v) = 1)
    (hy : (𝔼 z, 𝔼 v, |x z v-y z v|) ≤ E)
    (hc : 0 ≤ c) (ht : 0 < t) (hs : t*c ≤ 1/2)
    (hl : ∀ i, ∀ z z', (∀ j, j ≠ i → z j = z' j) → (𝔼 v, |y z v-y z' v|) ≤ c)
    (f : D → V → ℝ) (hf : ∀ d v, |f d v| ≤ 1) (pick : (∀ i, Z i) → D) :
    (𝔼 z, |testMean (x z) (f (pick z))|) ≤
      noise (Fintype.card I) (Fintype.card D) c t + 2*E := by
  let g (d : D) (z) := testMean (y z) (f d)
  have hm (d : D) : (𝔼 z, testMean (x z) (f d)) = 0 := by
    unfold testMean
    rw [Finset.expect_comm]
    simp only [← Finset.expect_mul,Finset.expect_sub_distrib,hx,Fintype.expect_const,
      sub_self,zero_mul]
    simp
  have hb (d : D) : |𝔼 z, g d z| ≤ E := by
    have hu := abs_mean (fun z => testMean (x z) (f d) - g d z)
    rw [Finset.expect_sub_distrib,hm,zero_sub,abs_neg] at hu
    exact hu.trans ((Finset.expect_le_expect fun z _ => mean_change _ _ _ (hf d)).trans hy)
  have ha := adaptive_bounded_differences g pick hc ht hs
    (fun d i z z' he => (mean_change _ _ _ (hf d)).trans (hl i z z' he))
  have h (z : ∀ i, Z i) : |testMean (x z) (f (pick z))| ≤
      (𝔼 v, |x z v-y z v|) + |g (pick z) z - 𝔼 u, g (pick z) u| + E := by
    let a := testMean (x z) (f (pick z))
    let b := g (pick z) z
    let m := 𝔼 u, g (pick z) u
    have he : a = (a-b)+(b-m)+m := by abel
    change |a| ≤ _
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (mean_change _ _ _ (hf (pick z))) le_rfl)) (hb _))
  refine (Finset.expect_le_expect fun z _ => h z).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add (add_le_add hy ha) le_rfl).trans_eq (by unfold noise; ring)

theorem complex_deletion (x y : (∀ i, Z i) → V → ℝ)
    (hx : ∀ v, (𝔼 z, x z v) = 1)
    (hy : (𝔼 z, 𝔼 v, |x z v-y z v|) ≤ E)
    (hc : 0 ≤ c) (ht : 0 < t) (hs : t*c ≤ 1/2)
    (hl : ∀ i, ∀ z z', (∀ j, j ≠ i → z j = z' j) → (𝔼 v, |y z v-y z' v|) ≤ c)
    (f : D → V → ℂ) (hf : ∀ d v, ‖f d v‖ ≤ 1) (pick : (∀ i, Z i) → D) :
    (𝔼 z, ‖∑ v, ((x z v - 1 : ℝ) : ℂ) * f (pick z) v‖) ≤
      Fintype.card V * (2*(noise (Fintype.card I) (Fintype.card D) c t + 2*E)) := by
  have hr := real_deletion x y hx hy hc ht hs hl (fun d v => (f d v).re)
    (fun d v => (Complex.abs_re_le_norm _).trans (hf d v)) pick
  have hi := real_deletion x y hx hy hc ht hs hl (fun d v => (f d v).im)
    (fun d v => (Complex.abs_im_le_norm _).trans (hf d v)) pick
  have he (a : V → ℝ) : |∑ v, a v| = (Fintype.card V : ℝ) * |𝔼 v, a v| := by
    by_cases hn : Nonempty V
    · rw [Fintype.expect_eq_sum_div_card,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V)),
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
    have : IsEmpty V := not_nonempty_iff.mp hn
    simp
  rw [two_mul]
  refine (Finset.expect_le_expect (fun z _ => Complex.norm_le_abs_re_add_abs_im
    (∑ v, ((x z v - 1 : ℝ) : ℂ) * f (pick z) v))).trans ?_
  simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,he,Finset.expect_add_distrib,
    ← Finset.mul_expect,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hr hi) (Nat.cast_nonneg _)

end SarnakK.PrimeTransfer.Ordered
