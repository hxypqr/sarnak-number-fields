module

public import SarnakK.MarkWaveMatrixHeight

/-!
# Common denominator bounds for rectangular matrix products
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open Matrix Hecke
open scoped Classical BigOperators

variable {I J L : Type} {A : Matrix I J ℚ} {B : Matrix J L ℚ} {b c : ℕ}

def realRows (A : Matrix I J ℚ) : Matrix I J ℝ := Matrix.of fun i j => (A i j:ℝ)

theorem realRows_apply (A : Matrix I J ℚ) (i j) : realRows A i j = (A i j:ℝ) := rfl

theorem realRows_mul [Fintype J] (A : Matrix I J ℚ) (B : Matrix J L ℚ) :
    realRows (A*B) = realRows A * realRows B := by
  ext
  simp [realRows_apply,mul_apply]

def matrixCost (b : ℕ) :=
  let D := b.factorial
  let H := D*(b+1)
  b + D*D + b*(H*H)

theorem matrixCost_tower {b : ℕ → ℕ} (hb : TowerBound b) :
    TowerBound (fun n => matrixCost (b n)) := by
  have hd := factorial_bound hb
  have hh := hd.mul (hb.add (TowerBound.const 1))
  exact (hb.add (hd.mul hd)).add (hb.mul (hh.mul hh))

theorem le_matrixCost (b : ℕ) : b ≤ matrixCost b :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

namespace MatrixSize

theorem mono (h : MatrixSize b A) (hb : b ≤ c) : MatrixSize c A := fun i j =>
  ⟨(h i j).1.trans hb,(h i j).2.trans hb⟩

theorem transpose (h : MatrixSize b A) : MatrixSize b Aᵀ := fun i j => h j i

theorem submatrix {P Q : Type} (h : MatrixSize b A) (f : P → I) (g : Q → J) :
    MatrixSize b (A.submatrix f g) := fun i j => h (f i) (g j)

theorem mul [Fintype J] (h : MatrixSize b A) (g : MatrixSize b B) (hj : Fintype.card J ≤ b) :
    MatrixSize (matrixCost b) (A*B) := by
  intro i l
  rw [mul_apply]
  have hh := ScaledCoeff.sum (by rw [Finset.card_univ]; exact hj :
    (Finset.univ : Finset J).card ≤ b) (f := fun j => A i j * B j l) fun j _ =>
      (ScaledCoeff.of_size (h i j).1 (h i j).2).mul (ScaledCoeff.of_size (g j l).1 (g j l).2)
  obtain ⟨hn,hd⟩ := hh.size (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  exact ⟨hn.trans (Nat.le_add_left _ _),
    hd.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))⟩

end MatrixSize
end SarnakK.PrimeTransfer.MarkWave
