module

public import SarnakK.MarkWaveSlices

/-!
# Measuring exceptional rows by their size

The site measure on a direction is grouped by its residue. The sum
over all directions is then taken with the direction probabilities.
This makes the bounds insensitive to empty fibres.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators

variable {D V : Type} [Fintype D] [Fintype V] {R : D → Type} [∀ d, Fintype (R d)]
    (q : ∀ d, V → R d) (p : D → ℝ)

def total (p : D → ℝ) (E : ∀ d, R d → ℝ) : ℝ := ∑ d, p d * ∑ r, E d r

def size (q : ∀ d, V → R d) (d : D) (r : R d) : ℝ := Fintype.card (Slice q d r)

def marked (q : ∀ d, V → R d) (A : ∀ d, R d → Prop) (d : D) (r : R d) : ℝ :=
  if A d r then size q d r else 0

omit [Fintype D] [∀ d, Fintype (R d)] in
theorem size_nonneg (d : D) (r : R d) : 0 ≤ size q d r := Nat.cast_nonneg _

omit [Fintype D] [∀ d, Fintype (R d)] in
theorem marked_nonneg (A : ∀ d, R d → Prop) (d : D) (r : R d) :
    0 ≤ marked q A d r := by
  unfold marked
  split
  · exact size_nonneg _ _ _
  · exact le_rfl

variable {p}

theorem total_size (hs : ∑ d, p d = 1) :
    total p (size q) = Fintype.card V := by
  unfold total size
  simp only [slice_card,← Finset.sum_mul,hs,one_mul]

theorem total_add (E G : ∀ d, R d → ℝ) :
    total p (fun d r => E d r + G d r) = total p E + total p G := by
  simp only [total,Finset.sum_add_distrib,mul_add]

theorem total_mul (E : ∀ d, R d → ℝ) (a : ℝ) :
    total p (fun d r => a * E d r) = a * total p E := by
  unfold total
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum,mul_left_comm]

theorem total_mono (hp : ∀ d, 0 ≤ p d) {E G : ∀ d, R d → ℝ}
    (h : ∀ d r, E d r ≤ G d r) : total p E ≤ total p G :=
  Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun r _ => h d r) (hp d)

theorem total_estimate (hp : ∀ d, 0 ≤ p d) (hs : ∑ d, p d = 1)
    {E G : ∀ d, R d → ℝ} {a b : ℝ}
    (h : ∀ d r, E d r ≤ a * size q d r + b * G d r) :
    total p E ≤ a * Fintype.card V + b * total p G := by
  refine (total_mono hp h).trans_eq ?_
  rw [total_add,total_mul,total_mul,total_size q hs]

end SarnakK.PrimeTransfer.MarkWave
