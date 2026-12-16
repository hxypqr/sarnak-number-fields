module

public import SarnakK.MarkWaveMass
public import SarnakK.MarkWaveSeparation

/-!
# Exceptional rows in the lifting argument

Good progressions need only handle one wave at a time. For the bad
progressions a trivial bound suffices. Their cost is measured by the
actual weighted proportion of sites lying on them.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators

variable {D V : Type} [Fintype D] [Fintype V] {R : D → Type} [∀ d, Fintype (R d)]
    {q : ∀ d, V → R d} {p : D → ℝ} {U : ∀ d r, Set (Slice q d r → ℂ)}
    {B W : Set (V → ℂ)} {τ : ℝ}

def LiftTest (q : ∀ d, V → R d) (p : D → ℝ) (U : ∀ d r, Set (Slice q d r → ℂ))
    (B W : Set (V → ℂ)) (τ : ℝ) : Prop :=
  ∀ w : Fin (steps τ) → V → ℂ, (∀ i, w i ∈ W ∧ unit (w i)) →
    ∃ A : ∀ d, R d → Prop, total p (marked q A) ≤ τ/8 * Fintype.card V ∧
      ∀ d r, ¬ A d r → ∀ f ∈ U d r, ∃ a, WaveCost B 1 a ∧
        |score f (sliceWord q d r (∑ i, w i))| ≤
          fraction q d r * score a (∑ i, w i) + steps τ * (τ/8) * size q d r

theorem LiftTest.compare [Nonempty V] (h : LiftTest q p U B W τ) (ht : 0 < τ)
    (hp : ∀ d, 0 ≤ p d) (hs : ∑ d, p d = 1) (hu : ∀ d r, ∀ f ∈ U d r, unit f)
    (f : D → V → ℂ) (hf : ∀ d r, WaveCost (U d r) 1 (sliceWord q d r (f d)))
    (w : Fin (steps τ) → V → ℂ) (hw : ∀ i, w i ∈ W ∧ unit (w i)) :
    ∃ a, WaveCost B 1 a ∧
      score (∑ d, p d • f d) (∑ i, w i) ≤
        score a (∑ i, w i) + steps τ * (τ/4) * Fintype.card V := by
  obtain ⟨A,hA,hl⟩ := h w hw
  let E := fun d r => steps τ * (τ/8) * size q d r + steps τ * marked q A d r
  have h₁ : ∀ d r, 0 ≤ steps τ * (τ/8) * size q d r :=
    fun d r => mul_nonneg (by positivity) (size_nonneg q d r)
  have h₂ : ∀ d r, 0 ≤ (steps τ:ℝ) * marked q A d r :=
    fun d r => mul_nonneg (Nat.cast_nonneg _) (marked_nonneg q A d r)
  have he : ∀ d r, 0 ≤ E d r := fun d r => add_nonneg (h₁ d r) (h₂ d r)
  have hb : total p E ≤ steps τ * (τ/4) * Fintype.card V := by
    unfold E
    rw [total_add,total_mul,total_mul,total_size q hs]
    linarith only [mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (steps τ))]
  have hL : Lift q U B (∑ i, w i) E := by
    intro d r g hg
    by_cases ha : A d r
    · refine ⟨0,.increase zero_le_one .zero,?_⟩
      rw [score_zero,mul_zero,zero_add]
      have hw' : ∀ v, ‖sliceWord q d r (∑ i, w i) v‖ ≤ (steps τ:ℝ) :=
        fun v => sum_bound (fun i => (hw i).2) v.val
      refine (score_bound (hu d r g hg) hw').trans ?_
      unfold E marked
      rw [ite_eq_left ha,mul_comm]
      exact le_add_of_nonneg_left (h₁ d r)
    · obtain ⟨a,ha',hl'⟩ := hl d r ha g hg
      exact ⟨a,ha',hl'.trans (by rw [← add_assoc]; exact le_add_of_nonneg_right (h₂ d r))⟩
  obtain ⟨a,ha,ha'⟩ := hL.average he p hp hs f hf
  exact ⟨a,ha,ha'.trans (add_le_add le_rfl hb)⟩

end SarnakK.PrimeTransfer.MarkWave
