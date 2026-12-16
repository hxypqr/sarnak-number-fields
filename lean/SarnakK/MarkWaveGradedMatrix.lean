module

public import SarnakK.MarkWaveMatrixProduct

/-!
# Matrices preserving the coordinate weights
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open Matrix
open scoped Classical BigOperators

variable {I J L : Type} {b : ℕ}

def GradedMatrix (w : I → ℕ) (v : J → ℕ) (A : Matrix I J ℚ) :=
  ∀ i j, w i < v j → A i j = 0

theorem GradedMatrix.mul [Fintype J] {w : I → ℕ} {v : J → ℕ} {u : L → ℕ}
    {A : Matrix I J ℚ} {B : Matrix J L ℚ} (ha : GradedMatrix w v A) (hb : GradedMatrix v u B) :
    GradedMatrix w u (A*B) := by
  intro i l h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hh : w i < v j
  · rw [ha i j hh,zero_mul]
  rw [hb j l (by omega),mul_zero]

def extractMatrix (f : I → J) : Matrix I J ℚ := Matrix.of fun i j => if f i = j then 1 else 0

theorem extract_size (f : I → J) (hb : 0 < b) : MatrixSize b (extractMatrix f) := by
  have hh : 1 ≤ b := hb
  intro i j
  simp only [extractMatrix,of_apply]
  split <;> simp [hh]

theorem extract_graded (f : I → J) (v : J → ℕ) : GradedMatrix (v ∘ f) v (extractMatrix f) := by
  intro i j h
  have hn : f i ≠ j := fun he => (ne_of_lt h) (congrArg v he)
  simp [extractMatrix,hn]

theorem extract_eval [Fintype J] (f : I → J) (x : J → ℝ) :
    realRows (extractMatrix f) *ᵥ x = x ∘ f := by
  funext i
  rw [mulVec,dotProduct,Finset.sum_eq_single (f i)]
  · simp [realRows_apply,extractMatrix]
  · intro j _ hj
    simp [realRows_apply,extractMatrix,hj.symm]
  simp

end SarnakK.PrimeTransfer.MarkWave
