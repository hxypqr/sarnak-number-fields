module

public import Mathlib

/-!
# Pinsker's inequality with the constant two

Use the rational minorant of the relative entropy integrand with
denominator x + 2. Its difference from the integrand has nonnegative
second derivative. Cauchy-Schwarz with weights p + 2q then yields
the sharp quadratic constant for the unhalved variation distance.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open Set Real

private def gap (x : ℝ) : ℝ :=
  x * log x - x + 1 - 3 / 2 * ((x - 1) ^ 2 / (x + 2))

private def slope (x : ℝ) : ℝ :=
  log x - 3 / 2 + (27 / 2) / (x + 2) ^ 2

private theorem gap_diff {x : ℝ} (hx : 0 < x) : HasDerivAt gap (slope x) x := by
  have ha : x + 2 ≠ 0 := by positivity
  have hi := hasDerivAt_id' x
  have hr := (((hi.sub_const 1).pow 2).fun_div (hi.add_const 2) ha).const_mul (3 / 2)
  have h := ((((hi.mul (Real.hasDerivAt_log hx.ne')).sub hi).add_const 1).sub hr)
  convert h using 1
  · rfl
  simp only [slope,Pi.pow_apply]
  field_simp <;> ring

private theorem slope_diff {x : ℝ} (hx : 0 < x) :
    HasDerivAt slope (((x - 1) ^ 2 * (x + 8)) / (x * (x + 2) ^ 3)) x := by
  have ha : x + 2 ≠ 0 := by positivity
  have hr := (hasDerivAt_const x ((27 : ℝ) / 2)).fun_div
    (((hasDerivAt_id' x).add_const 2).pow 2) (pow_ne_zero 2 ha)
  have h := ((Real.hasDerivAt_log hx.ne').sub_const (3 / 2)).add hr
  convert h using 1
  · rfl
  simp only [Pi.pow_apply]
  field_simp <;> ring

private theorem gap_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ gap x := by
  have hm : MonotoneOn slope (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (f' := fun y => ((y - 1) ^ 2 * (y + 8)) / (y * (y + 2) ^ 3))
      (fun y hy => (slope_diff hy).continuousAt.continuousWithinAt)
      (fun y hy => (slope_diff (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have h : 0 < y := interior_subset hy
    positivity
  have hc : ContinuousOn gap (Ioi 0) := fun _ hy =>
    (gap_diff hy).continuousAt.continuousWithinAt
  have hg : gap 1 = 0 := by norm_num [gap]
  have hs : slope 1 = 0 := by norm_num [slope]
  have ho : (1 : ℝ) ∈ Ioi 0 := zero_lt_one
  rcases le_total x 1 with h | h
  · have sub : Ioc (0:ℝ) 1 ⊆ Ioi 0 := fun _ hy => hy.1
    have ha : AntitoneOn gap (Ioc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1) (f' := slope) (hc.mono sub)
        (fun y hy => (gap_diff (sub (interior_subset hy))).hasDerivWithinAt) ?_
      exact fun y hy => (hm (sub (interior_subset hy)) ho (interior_subset hy).2).trans_eq hs
    exact hg.symm.trans_le (ha ⟨hx,h⟩ ⟨zero_lt_one,le_rfl⟩ h)
  · have sub : Ici (1:ℝ) ⊆ Ioi 0 := fun _ hy => zero_lt_one.trans_le hy
    have ha : MonotoneOn gap (Ici 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) (f' := slope) (hc.mono sub)
        (fun y hy => (gap_diff (sub (interior_subset hy))).hasDerivWithinAt) ?_
      exact fun y hy => hs.symm.trans_le (hm ho (sub (interior_subset hy)) (interior_subset hy))
    exact hg.symm.trans_le (ha (mem_Ici.mpr le_rfl) h h)

theorem pinsker_atom {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < p → 0 < q) :
    3 * (p - q)^2 ≤ (p + 2*q) * (2 * (p * log (p / q) - p + q)) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    nlinarith [sq_nonneg q]
  have hq' := ha h
  have hpos : 0 < p + 2*q := by positivity
  have hrat : 0 < p/q + 2 := by positivity
  have hg := mul_nonneg (mul_pos hq' hpos).le (gap_nonneg (div_pos h hq'))
  have he : q * (p + 2*q) * gap (p/q) =
      (p + 2*q) * (p * log (p/q) - p + q) - 3/2 * (p - q)^2 := by
    unfold gap
    field_simp
  rw [he] at hg
  linarith only [hg]

variable {A : Type} [Fintype A]

theorem finite_pinsker (p q : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ha : ∀ i, 0 < p i → 0 < q i) (h1 : ∑ i, p i = 1) (h2 : ∑ i, q i = 1) :
    (∑ i, |p i - q i|)^2 ≤ 2 * ∑ i, p i * log (p i / q i) := by
  let w (i : A) := p i + 2 * q i
  let k (i : A) := 2 * (p i * log (p i / q i) - p i + q i) / 3
  have hw (i : A) (_ : i ∈ (Finset.univ : Finset A)) : 0 ≤ w i :=
    add_nonneg (hp i) (mul_nonneg (by norm_num) (hq i))
  have hk (i : A) (_ : i ∈ (Finset.univ : Finset A)) : 0 ≤ k i := by
    rcases (hp i).eq_or_lt with h|h
    · simp only [k,← h,zero_mul,sub_zero,zero_add]
      exact div_nonneg (mul_nonneg (by norm_num) (hq i)) (by norm_num)
    have hi : 0 < w i := add_pos h (mul_pos (by norm_num) (ha i h))
    apply le_of_mul_le_mul_left _ hi
    unfold w k
    linarith only [pinsker_atom (hp i) (hq i) (ha i),sq_nonneg (p i - q i)]
  have hb (i : A) (_ : i ∈ (Finset.univ : Finset A)) : |p i - q i|^2 ≤ w i * k i := by
    rw [sq_abs]
    unfold w k
    linarith only [pinsker_atom (hp i) (hq i) (ha i)]
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => |p i - q i|) hw hk hb).trans_eq ?_
  simp only [w,k,← Finset.sum_div,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,h1,h2]
  ring

end SarnakK.Information
