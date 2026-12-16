module

public import SarnakK.HeckeBridgeHits
public import SarnakK.RowBridgeDependent

/-!
# Simultaneous control over a finite dictionary of block tests

The selected record may depend on every residue. Only the logarithm
of the number of records enters the estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
    {q : ∀ i, V → Z i} {a : I → ℝ} {d A t : ℝ}

def maxCharge (n k : ℕ) (d A t : ℝ) : ℝ :=
  (Real.log (2 * (k : ℝ)) + 2 * t^2 * (d*A) * ((n : ℝ)*A)) / t

def blockError (q : ∀ i, V → Z i) (a : I → ℝ) (z : ∀ i, Z i) (f : V → ℂ) : ℂ :=
  ∑ v, ((localMark q a z v - 1 : ℝ) : ℂ) * f v

omit [DecidableEq I] in
theorem ShortBand.score_sum (h : ShortBand q a d) (f : V → ℝ) (z : ∀ i, Z i) :
    separateSum (hitScore q a f) z = ∑ v, (localMark q a z v - 1) * f v := by
  rw [separateSum,Finset.sum_sub_distrib]
  simp only [hitScore_mean]
  rw [← Finset.sum_mul,h.one,one_mul]
  unfold hitScore
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,sub_mul,one_mul,Finset.sum_sub_distrib]
  rfl

variable [Fintype J] [Nonempty J]

theorem ShortBand.signed_max (h : ShortBand q a d) (f : J → V → ℝ)
    (hf : ∀ j v, |f j v| ≤ A) (hA : 0 ≤ A) (ht : 0 < t)
    (hs : t * (d*A) ≤ 1/2) (pick : (∀ i, Z i) → J) :
    (𝔼 z, |∑ v, (localMark q a z v - 1) * f (pick z) v|) ≤
      maxCharge (Fintype.card V) (Fintype.card J) d A t := by
  have hh := separateSum_max (fun j => hitScore q a (f j))
    (fun i => a i * (Fintype.card V * A))
    (fun j => h.score_bound _ (hf j) hA) (fun j => h.score_abs_mean _ (hf j)) ht hs pick
  simp only [h.score_sum,← Finset.sum_mul,h.one,one_mul] at hh
  exact hh

theorem ShortBand.complex_max (h : ShortBand q a d) (f : J → V → ℂ)
    (hf : ∀ j v, ‖f j v‖ ≤ A) (hA : 0 ≤ A) (ht : 0 < t)
    (hs : t * (d*A) ≤ 1/2) (pick : (∀ i, Z i) → J) :
    (𝔼 z, ‖blockError q a z (f (pick z))‖) ≤
      2 * maxCharge (Fintype.card V) (Fintype.card J) d A t := by
  have hr := h.signed_max (fun j v => (f j v).re)
    (fun j v => (Complex.abs_re_le_norm _).trans (hf j v)) hA ht hs pick
  have hi := h.signed_max (fun j v => (f j v).im)
    (fun j v => (Complex.abs_im_le_norm _).trans (hf j v)) hA ht hs pick
  refine (Finset.expect_le_expect (s := Finset.univ) (fun z _ =>
    Complex.norm_le_abs_re_add_abs_im (blockError q a z (f (pick z))))).trans ?_
  rw [Finset.expect_add_distrib,two_mul]
  simp only [blockError,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  exact add_le_add hr hi

end SarnakK.RecordFit
