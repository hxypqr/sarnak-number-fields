module

public import SarnakK.BoxEmbedding

/-! # Pairing a real word with an arbitrary function on the ambient group -/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped BigOperators Classical

variable {G A : Type} [AddCommGroup G] [AddCommGroup A] [Fintype A]
  {B : Finset G} {ρ : G →+ A}

theorem real_zero_pairing (hB : PreservesDiff B ρ) (f : G → ℝ) (D : A → ℝ) :
    (∑ x ∈ B, f x * D (ρ x)) =
      ∑ t : A, (extendZero B ρ (fun x => (f x : ℂ)) t).re * D t := by
  let F (t : A) := (extendZero B ρ (fun x => (f x : ℂ)) t).re * D t
  calc
    _ = ∑ t ∈ B.image ρ, F t := by
      rw [Finset.sum_image hB.injOn]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [F, extendZero_apply hB _ hx, Complex.ofReal_re]
    _ = _ := by
      refine Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => ?_)
      have hz : extendZero B ρ (fun y => (f y : ℂ)) t = 0 := by
        by_contra h
        exact ht (Finset.mem_image.mpr (extendZero_support h))
      simp only [F, hz, Complex.zero_re, zero_mul]

end SarnakK
