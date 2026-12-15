module

public import SarnakK.RobustPaths

/-!
# Restricting the operator comparison to the surviving centres

Removing vertices extends each test by zero on the discarded set.
When the vertex mass changes from m to m', the factor m / m' in
the kernel keeps its action fixed. The quadratic form bound therefore
retains exactly the same error, even if the new set is empty.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type} {A S : Finset V} {m m' ε : ℝ}

def extendCentre (f : ↥S → ℝ) (x : V) : ℝ :=
  if h : x ∈ S then f ⟨x, h⟩ else 0

theorem sum_zero_extension (hsub : S ⊆ A) (f : ↥S → ℝ) (g : V → ℝ) :
    (∑ x : ↥A, extendCentre f x.val * g x.val) = ∑ x : ↥S, f x * g x.val := by
  have hzero (x : V) (_ : x ∈ A) (hx : x ∉ S) : extendCentre f x * g x = 0 := by
    simp [extendCentre, hx]
  rw [Finset.sum_coe_sort A (fun x => extendCentre f x * g x),
    ← Finset.sum_subset (f := fun x => extendCentre f x * g x) hsub hzero,
    ← Finset.sum_coe_sort S (fun x => extendCentre f x * g x)]
  exact Finset.sum_congr rfl fun x _ => by simp [extendCentre, x.property]

theorem step_zero_extension (m : ℝ) (hm' : 0 < m') (hsub : S ⊆ A)
    (E : V → V → ℝ) (f : ↥S → ℝ) (x : V) :
    (m * ∑ y : ↥A, E x y.val * extendCentre f y.val) =
      m' * ∑ y : ↥S, m / m' * E x y.val * f y := by
  have he : (∑ y : ↥A, E x y.val * extendCentre f y.val) =
      ∑ y : ↥S, E x y.val * f y := by
    simpa only [mul_comm] using sum_zero_extension hsub f (E x)
  rw [he, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc (m / m'), ← mul_assoc m', mul_div_cancel₀ _ hm'.ne']

/-- Equality of the pairings before applying the outer vertex mass. -/
theorem compressed_pairing (m : ℝ) (hm' : 0 < m') (hsub : S ⊆ A)
    (E : V → V → ℝ) (f g : ↥S → ℝ) :
    (∑ x : ↥A, extendCentre f x.val *
        step m (fun i j : ↥A => E i.val j.val) (fun i => extendCentre g i.val) x) =
      ∑ x : ↥S, f x * step m' (fun i j : ↥S => m / m' * E i.val j.val) g x := by
  unfold step
  rw [sum_zero_extension hsub f (fun x => m * ∑ y : ↥A, E x y.val * extendCentre g y.val)]
  exact Finset.sum_congr rfl fun x _ =>
    congrArg (f x * ·) (step_zero_extension m hm' hsub E g x.val)

theorem compressed_error (hm : 0 < m) (hm' : 0 < m') (hsub : S ⊆ A)
    (E : V → V → ℝ)
    (hE : ∀ f : ↥A → ℝ, |m * ∑ x, f x * step m (fun i j : ↥A => E i.val j.val) f x| ≤
      ε * (m * ∑ x, f x ^ 2)) :
    ∀ f : ↥S → ℝ, |m' * ∑ x, f x * step m' (fun i j : ↥S => m / m' * E i.val j.val) f x| ≤
      ε * (m' * ∑ x, f x ^ 2) := by
  intro f
  have hsq : (∑ x : ↥A, extendCentre f x.val ^ 2) = ∑ x : ↥S, f x ^ 2 := by
    have hval (x : ↥S) : extendCentre f x.val = f x := by simp [extendCentre, x.property]
    simpa only [sq, hval] using sum_zero_extension hsub f (extendCentre f)
  have h := hE (fun x => extendCentre f x.val)
  rw [compressed_pairing m hm' hsub E f f, hsq, abs_mul, abs_of_pos hm, mul_left_comm ε m] at h
  rw [abs_mul, abs_of_pos hm', mul_left_comm ε m']
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h hm) hm'.le

end SarnakK.RobustSet
