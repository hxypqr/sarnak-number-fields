module

public import SarnakK.MarkVariance

/-!
# One residue per prime on a short block

An individual prime may hit at most one site. Thus each independent
summand is bounded by its weight times its alphabet size, even when
the coefficients vary with the test. Its first absolute moment is
proportional to its weight alone.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]

structure ShortBand (q : ∀ i, V → Z i) (a : I → ℝ) (d : ℝ) : Prop where
  one : ∑ i, a i = 1
  nonneg : ∀ i, 0 ≤ a i
  cap : ∀ i, a i * Fintype.card (Z i) ≤ d
  inj : ∀ i, Function.Injective (q i)

def localMark (q : ∀ i, V → Z i) (a : I → ℝ) (z : ∀ i, Z i) (v : V) : ℝ :=
  mixture a (fun i => q i v) z

def hitScore (q : ∀ i, V → Z i) (a : I → ℝ) (f : V → ℝ) (i : I) (x : Z i) : ℝ :=
  ∑ v, a i * residueHit q i x v * f v

variable {q : ∀ i, V → Z i} {a : I → ℝ} {d A : ℝ}

omit [DecidableEq I] [Fintype V] in
theorem ShortBand.mark_nonneg (h : ShortBand q a d) (z : ∀ i, Z i) (v : V) :
    0 ≤ localMark q a z v := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg (h.nonneg i) ?_
  unfold hit residueHit
  split <;> positivity

omit [Fintype V] in
theorem ShortBand.mark_mean (h : ShortBand q a d) (v : V) :
    (𝔼 z, localMark q a z v) = 1 :=
  mixture_mean _ _ h.one

omit [Fintype V] in
theorem ShortBand.mark_second (h : ShortBand q a d) (v : V) :
    (𝔼 z, (localMark q a z v)^2) ≤ 1 + d :=
  mixture_second _ _ h.one h.nonneg h.cap

omit [Fintype V] in
theorem ShortBand.clipped (h : ShortBand q a d) (v : V) {R : ℝ} (hR : 0 < R) :
    (𝔼 z, (localMark q a z v - min (localMark q a z v) R)) ≤ (1 + d) / R := by
  rw [le_div_iff₀ hR,Finset.expect_mul]
  refine le_trans (Finset.expect_le_expect ?_) (h.mark_second v)
  intro z _
  have hp := h.mark_nonneg z v
  rcases le_total (localMark q a z v) R with hh|hh
  · rw [min_eq_left hh,sub_self,zero_mul]
    exact sq_nonneg _
  · rw [min_eq_right hh]
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr hh),sq_nonneg R]

omit [Fintype I] [DecidableEq I] in
theorem hitScore_mean (q : ∀ i, V → Z i) (a : I → ℝ) (f : V → ℝ) (i : I) :
    (𝔼 x, hitScore q a f i x) = a i * ∑ v, f v := by
  unfold hitScore
  rw [Finset.expect_sum_comm]
  simp only [← Finset.expect_mul,← Finset.mul_expect,residueHit_mean,mul_one,Finset.mul_sum]

omit [DecidableEq I] in
theorem ShortBand.score_bound (h : ShortBand q a d) (f : V → ℝ)
    (hf : ∀ v, |f v| ≤ A) (hA : 0 ≤ A) (i : I) (x : Z i) :
    |hitScore q a f i x| ≤ d * A := by
  have ha := h.nonneg i
  have hp := (mul_nonneg ha (Nat.cast_nonneg _)).trans (h.cap i)
  by_cases hx : ∃ v, x = q i v
  · obtain ⟨v,rfl⟩ := hx
    unfold hitScore
    rw [Finset.sum_eq_single v]
    · rw [residueHit,ite_eq_left rfl,abs_mul,abs_of_nonneg (by positivity :
        0 ≤ a i * (Fintype.card (Z i) : ℝ))]
      exact mul_le_mul (h.cap i) (hf v) (abs_nonneg _) hp
    · intro w _ hw
      have hne : q i v ≠ q i w := fun he => hw ((h.inj i he).symm)
      simp [residueHit,hne]
    · simp
  · have hne (v : V) : x ≠ q i v := fun he => hx ⟨v,he⟩
    simp only [hitScore,residueHit,hne,ite_false,mul_zero,zero_mul,Finset.sum_const_zero,abs_zero]
    exact mul_nonneg hp hA

omit [DecidableEq I] in
theorem ShortBand.score_abs_mean (h : ShortBand q a d) (f : V → ℝ)
    (hf : ∀ v, |f v| ≤ A) (i : I) :
    (𝔼 x, |hitScore q a f i x|) ≤ a i * (Fintype.card V * A) := by
  calc
    _ ≤ 𝔼 x, hitScore q a (fun v => |f v|) i x := by
      refine Finset.expect_le_expect fun x _ => ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [abs_mul,abs_of_nonneg (mul_nonneg (h.nonneg i) ?_)]
      unfold residueHit
      split <;> positivity
    _ = a i * (∑ v, |f v|) := hitScore_mean _ _ _ _
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (h.nonneg i)
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun v _ => hf v))

end SarnakK.RecordFit
