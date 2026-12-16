module

public import SarnakK.MulDifference
public import SarnakK.CompactDifference

/-!
# Finite differences along an orbit

Agreement of two orbit sums through time k suffices to identify their
k-th forward differences at the starting point.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke

variable {G V ι : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Monoid V]

/-- Transfer a finite orbit expansion to its iterated multiplicative difference. -/
theorem orbit_difference (h : G) (H : C(G, ℂ)) (y : G) (a : V) (x : ι → V)
    (f : V → ℂ) (S : Finset ι) (k : ℕ)
    (hsum : ∀ j : ℕ, j ≤ k → H (h ^ j * y) = ∑ e ∈ S, f (a ^ j * x e)) :
    (CompactFourier.difference h)^[k] H y = ∑ e ∈ S, (mulStep a)^[k] f (x e) := by
  induction k generalizing H f with
  | zero => simpa using hsum 0 le_rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    apply ih
    intro j hj
    rw [CompactFourier.difference_apply, ← mul_assoc, ← pow_succ',
      hsum (j + 1) (Nat.succ_le_succ hj), hsum j (hj.trans (Nat.le_succ k)),
      ← Finset.sum_sub_distrib]
    simp only [mulStep, pow_succ', mul_assoc]

end SarnakK.Hecke
