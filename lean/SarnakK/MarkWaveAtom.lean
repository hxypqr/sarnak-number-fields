module

public import SarnakK.MarkWaveScore

/-!
# Passing from an absolute convex cost to a single atom

For a fixed test every finite mixture is dominated by a single
atom, possibly the zero word. This avoids taking a supremum over
an infinite dictionary and applies even when a slice is empty.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators

variable {V : Type} [Fintype V] {U : Set (V → ℂ)} {f : V → ℂ} {c : ℝ}

theorem dominant (h : WaveCost U c f) (Z : V → ℂ) :
    ∃ u ∈ insert 0 U, |score f Z| ≤ c * |score u Z| := by
  induction h with
  | zero => exact ⟨0,Set.mem_insert _ _,by rw [score_zero,abs_zero,zero_mul]⟩
  | @atom a ha => exact ⟨a,Set.mem_insert_of_mem _ ha,by rw [one_mul]⟩
  | scale r _ ih =>
    obtain ⟨u,hu,he⟩ := ih
    exact ⟨u,hu,by rw [score_scale,abs_mul,mul_assoc]
                   exact mul_le_mul_of_nonneg_left he (abs_nonneg _)⟩
  | @sub a b A B ha hb ih ij =>
    obtain ⟨u,hu,h₁⟩ := ih
    obtain ⟨v,hv,h₂⟩ := ij
    rw [score_sub]
    have h := (abs_sub _ _).trans (add_le_add h₁ h₂)
    rcases le_total |score u Z| |score v Z| with he|he
    · refine ⟨v,hv,h.trans ?_⟩
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left he ha.nonneg) le_rfl
    · refine ⟨u,hu,h.trans ?_⟩
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he hb.nonneg)
  | increase h _ ih =>
    obtain ⟨u,hu,he⟩ := ih
    exact ⟨u,hu,he.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩

theorem single (h : WaveCost U 1 f) (Z : V → ℂ) :
    ∃ u ∈ insert 0 U, |score f Z| ≤ |score u Z| := by
  simpa only [one_mul] using dominant h Z

theorem score_bound {Z : V → ℂ} {r : ℝ} (hf : unit f) (hZ : ∀ v, ‖Z v‖ ≤ r) :
    |score f Z| ≤ Fintype.card V * r := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ => r) ?_).trans_eq ?_)
  · exact fun i _ => (dot_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hf i)).trans
      (hZ i))
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

omit [Fintype V] in
theorem sum_bound {n : ℕ} {w : Fin n → V → ℂ} (h : ∀ i, unit (w i)) (v : V) :
    ‖(∑ i, w i) v‖ ≤ (n:ℝ) := by
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i v)).trans_eq ?_)
  simp

end SarnakK.PrimeTransfer.MarkWave
