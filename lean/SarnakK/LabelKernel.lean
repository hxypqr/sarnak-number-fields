module

public import SarnakK.LabelMultiplicity
public import SarnakK.KernelCompression

/-!
# Normalizing a labelled graph on a pruned set of centres

The denominator N is the original number of prime elements. In particular,
deleting edges does not increase the weights of the surviving edges.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical BigOperators
open SarnakK.RobustSet

variable {α V : Type} (E : Finset (α × α)) (z : α → V)
    (S : Finset V) {L N : ℝ}

def labelsOn (x y : ↥S) : ℕ := edgeCount E z x.val y.val

def labelKernel (L N : ℝ) (x y : ↥S) : ℝ := L / N ^ 2 * (labelsOn E z S x y : ℝ)

theorem labelKernel_nonneg (hL : 0 < L) (N : ℝ) (x y : ↥S) :
    0 ≤ labelKernel E z S L N x y := by
  unfold labelKernel
  positivity

theorem labelKernel_symm (hs : ∀ a b, (a,b) ∈ E → (b,a) ∈ E)
    (L N : ℝ) (x y : ↥S) : labelKernel E z S L N x y = labelKernel E z S L N y x := by
  unfold labelKernel labelsOn
  rw [edgeCount_symm E z hs x.val y.val]

theorem labelKernel_row (hL : 0 < L) (N : ℝ) (x : ↥S) :
    (1 / L) * (∑ y, labelKernel E z S L N x y) =
      (outgoing E z S x.val).card / N ^ 2 := by
  have hcast : (∑ y : ↥S, (labelsOn E z S x y : ℝ)) = (outgoing E z S x.val).card := by
    unfold labelsOn
    exact_mod_cast edgeCount_row E z S x
  unfold labelKernel
  rw [← Finset.mul_sum, hcast, ← mul_assoc, ← mul_div_assoc, one_div, inv_mul_cancel₀ hL.ne']
  ring

theorem labelKernel_bounds (hL : 0 < L) (hN : 0 < N) {d : ℝ}
    (hmin : ∀ x ∈ S, d * N ^ 2 ≤ ((outgoing E z S x).card : ℝ))
    (hmax : ∀ x ∈ S, ((outgoing E z S x).card : ℝ) ≤ N ^ 2) :
    (∀ x, d ≤ (1 / L) * ∑ y, labelKernel E z S L N x y) ∧
    (∀ x, ((1 / L) * ∑ y, labelKernel E z S L N x y) ≤ 1) := by
  constructor
  · intro x
    rw [labelKernel_row E z S hL, le_div_iff₀ (sq_pos_of_pos hN)]
    exact hmin x.val x.property
  · intro x
    rw [labelKernel_row E z S hL, div_le_iff₀ (sq_pos_of_pos hN), one_mul]
    exact hmax x.val x.property

/-- Restrict the comparison from the original centres to the pruned
ones and change the ambient volume from Y^D to L. The error in the
quadratic form is unchanged. -/
theorem labelKernel_majorant {A : Finset V} (hsub : S ⊆ A)
    {Y C ε : ℝ} (hY : 0 < Y) (hL : 0 < L) (N : ℝ)
    (F : V → V → ℝ)
    (hdom : ∀ x ∈ A, ∀ y ∈ A, Y / N ^ 2 * (edgeCount E z x y : ℝ) ≤ C + F x y)
    (hF : ∀ f : ↥A → ℝ, |(1 / Y) * ∑ x, f x * step (1 / Y) (fun i j : ↥A => F i.val j.val) f x| ≤
      ε * ((1 / Y) * ∑ x, f x ^ 2)) :
    ∃ G : ↥S → ↥S → ℝ,
      (∀ x y, labelKernel E z S L N x y ≤ (L / Y) * C + G x y) ∧
      (∀ f : ↥S → ℝ, |(1 / L) * ∑ x, f x * step (1 / L) G f x| ≤
        ε * ((1 / L) * ∑ x, f x ^ 2)) := by
  refine ⟨fun x y => (1 / Y) / (1 / L) * F x.val y.val, ?_,
    compressed_error (by positivity) (by positivity) hsub F hF⟩
  intro x y
  have h := mul_le_mul_of_nonneg_left (hdom x.val (hsub x.property) y.val (hsub y.property))
    (show 0 ≤ L / Y by positivity)
  have hratio : (1 / Y) / (1 / L) = L / Y := by field_simp
  rw [hratio]
  rw [mul_add, ← mul_assoc, ← mul_div_assoc, div_mul_cancel₀ _ hY.ne'] at h
  exact h

end SarnakK.Overlap
