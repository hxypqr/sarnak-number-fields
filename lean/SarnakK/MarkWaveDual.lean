module

public import SarnakK.MarkWaveUniform

/-!
# From normalized comparisons to raw scores

The test in the lifting lemma sees the arithmetic mean of the
witnesses. The separating argument uses the unnormalized sum. The
conversion below works even on an empty progression.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators

variable {V : Type} [Fintype V]

theorem card_mean (f : V → ℝ) :
    (Fintype.card V:ℝ) * (𝔼 v, f v) = ∑ v, f v := by
  cases isEmpty_or_nonempty V with
  | inl h => simp
  | inr h =>
    rw [Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

theorem normalized_score {n : ℕ} (hn : 0 < n) (f Z : V → ℂ) :
    (n:ℝ) * (Fintype.card V * (𝔼 v, dot (f v) (((n:ℝ)⁻¹ • Z) v))) = score f Z := by
  rw [card_mean]
  change (n:ℝ) * score f ((n:ℝ)⁻¹ • Z) = _
  rw [score_comm,score_scale,mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne'),score_comm]

theorem score_phase (f Z : V → ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧
    |score f Z| = score (fun v => c * f v) Z := by
  rcases le_total 0 (score f Z) with h|h
  · exact ⟨1,norm_one,by simp [abs_of_nonneg h]⟩
  refine ⟨-1,by simp,?_⟩
  rw [abs_of_nonpos h,show (fun v => (-1:ℂ) * f v) = (-1:ℝ) • f by ext; simp,
    score_scale,neg_one_mul]

variable {D : Type} {R : D → Type} {q : ∀ d, V → R d} {d : D} {r : R d}
    {c : ℂ} {n : ℕ} {t : ℝ} {f : Slice q d r → ℂ} {Z b : V → ℂ}

theorem local_to_global (hn : 0 < n) (hc : |score f (sliceWord q d r Z)| =
    score (fun v => c * f v) (sliceWord q d r Z))
    (h : (𝔼 v : Slice q d r, dot (c*f v) (((n:ℝ)⁻¹ • Z) v.val)) ≤
      (𝔼 v, dot (b v) (((n:ℝ)⁻¹ • Z) v)) + t) :
    |score f (sliceWord q d r Z)| ≤ fraction q d r * |score b Z| + n*t*size q d r := by
  have he := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card (Slice q d r)))
  have h' := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)
  rw [hc,← normalized_score hn (fun v => c * f v) (sliceWord q d r Z)]
  refine h'.trans ?_
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (le_abs_self _) (fraction_nonneg q d r)) le_rfl)
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    have : IsEmpty (Slice q d r) := ⟨fun x => h.false x.val⟩
    simp [fraction,size]
  | inr h =>
    rw [← normalized_score hn b Z]
    have hv : (Fintype.card V:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    unfold fraction size
    exact le_of_eq (by field_simp)

end SarnakK.PrimeTransfer.MarkWave
