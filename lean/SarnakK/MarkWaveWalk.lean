module

public import SarnakK.MarkWaveMixing

/-!
# Smoothing an energy by a finite walk

The smoothing domain can have much larger side length than the
original cube. Expanding the outer summation box by one step at a
time is enough to majorize the original energy.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] {B : Finset G}

theorem walk_sum (B : Finset G) (n : ℕ) {I : Type} (s : Finset I) (f : I → G → ℝ)
    (x : G) : walk B n (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, walk B n (f i) x := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [walk,Finset.expect_sum_comm]
    exact ih (fun i y => 𝔼 b ∈ B, f i (y+b))

theorem walk_le (hn : B.Nonempty) (n : ℕ) {f : G → ℝ} {c : ℝ}
    (h : ∀ x, f x ≤ c) (x : G) : walk B n f x ≤ c := by
  induction n generalizing f with
  | zero => exact h x
  | succ n ih =>
    rw [walk]
    exact ih (fun _ => Finset.expect_le hn (fun _ _ => h _))

theorem walk_step_cover (hn : B.Nonempty) {S T : Finset G}
    (h : ∀ x ∈ S, ∀ b ∈ B, x-b ∈ T)
    {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S, f x ≤ ∑ x ∈ T, 𝔼 b ∈ B, f (x+b) := by
  rw [← Finset.expect_sum_comm]
  refine (Finset.expect_const hn (∑ x ∈ S, f x)).symm.le.trans ?_
  apply Finset.expect_le_expect
  intro b hb
  let s := S.image (fun x => x-b)
  have hs : s ⊆ T := Finset.image_subset_iff.mpr (fun x hx => h x hx b hb)
  refine le_trans (le_of_eq ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hf _))
  unfold s
  have hin : Function.Injective (fun x : G => x-b) :=
    fun x y he => by simpa only [sub_add_cancel] using congrArg (· + b) he
  rw [Finset.sum_image hin.injOn]
  simp

theorem walk_cover (hn : B.Nonempty) (Q : ℕ → Finset G)
    (h : ∀ i, ∀ x ∈ Q i, ∀ b ∈ B, x-b ∈ Q (i+1))
    (n : ℕ) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ Q 0, f x ≤ ∑ x ∈ Q n, walk B n f x := by
  induction n generalizing Q f with
  | zero => exact le_rfl
  | succ n ih =>
    refine (walk_step_cover hn (h 0) hf).trans ?_
    simp only [walk]
    exact ih (fun i => Q (i+1)) (fun i => h (i+1))
      (fun x => Finset.expect_nonneg (fun _ _ => hf _))

end SarnakK.PrimeTransfer.MarkWave
