module

public import SarnakK.MarkWaveColumnBasis

/-!
# A dual basis adapted to the image of a projection

Pivoting a second time, now on the transpose and in reverse weight
order, gives coordinates on the image whose coefficients only involve
variables of no larger weight. All remaining variables are free in
the kernel.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open Matrix Hecke
open scoped Classical BigOperators

variable {I J : Type} [Fintype J] {b : ℕ}

theorem ColumnBasis.recover_matrix {w : I → ℕ} {A : Matrix I J ℚ}
    (C : ColumnBasis A w b) : C.P * A.submatrix (fun i : ↥C.axes => i.val) id = A := by
  ext i j
  have he := congrFun (C.recover (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one] at he
  change (∑ l : ↥C.axes, (C.P i l:ℝ) * (A l.val j:ℝ)) = (A i j:ℝ) at he
  rw [Matrix.mul_apply]
  change (∑ l : ↥C.axes, C.P i l * A l.val j) = A i j
  exact_mod_cast he

structure DualRows (Q : Matrix I J ℚ) (w : J → ℕ) (b : ℕ) where
  rows : Finset I
  axes : Finset J
  P : Matrix J ↥axes ℚ
  R : Matrix ↥rows ↥axes ℚ
  size : MatrixSize b P
  bound : MatrixSize b R
  unit : ∀ i j : ↥axes, P i.val j = if i = j then 1 else 0
  high : ∀ i (j : ↥axes), w j.val < w i → P i j = 0
  read : ∀ x, realRows Pᵀ *ᵥ x = realRows Rᵀ *ᵥ (fun i => (realRows Q *ᵥ x) i.val)
  determine : ∀ x y, realRows Pᵀ *ᵥ x = realRows Pᵀ *ᵥ y →
    realRows Q *ᵥ x = realRows Q *ᵥ y

namespace DualRows

theorem exists_dual [Fintype I] (w : J → ℕ) {Q : Matrix I J ℚ} (h : MatrixSize b Q)
    (hj : Fintype.card J ≤ b) : Nonempty (DualRows Q w (basisCost b)) := by
  obtain ⟨u,hu,hv⟩ := weighted_pivots (fun i => realRows Q i) (fun _ => 0)
  let A := (Q.submatrix (fun i : ↥u => i.val) id)ᵀ
  let N := Finset.univ.sup w
  have hinj : Function.Injective (realRows A).mulVec :=
    Matrix.mulVec_injective_iff.mpr hu.linearIndependent
  have ha : MatrixSize b A := (h.submatrix _ _).transpose
  obtain ⟨C⟩ := ColumnBasis.exists_basis (fun j => N - w j) ha hj hinj
  refine ⟨⟨u,C.axes,C.P,C.R,C.size,C.bound,C.pivot_entry,?_,?_,?_⟩⟩
  · intro i j hj'
    apply C.low
    have hh : w i ≤ N := Finset.le_sup (f := w) (Finset.mem_univ _)
    omega
  · intro x
    rw [C.relate,Matrix.transpose_mul,realRows_mul,← Matrix.mulVec_mulVec]
    rfl
  intro x y he
  have hr : realRows Aᵀ *ᵥ x = realRows Aᵀ *ᵥ y := by
    have hc : Aᵀ = (A.submatrix (fun i : ↥C.axes => i.val) id)ᵀ*C.Pᵀ := by
      rw [← Matrix.transpose_mul,C.recover_matrix]
    rw [hc,realRows_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he]
  funext i
  refine equal_on_span (v := fun i => realRows Q i) ?_ (hv i)
  exact fun j hj' => congrFun hr ⟨j,hj'.1⟩

end DualRows
end SarnakK.PrimeTransfer.MarkWave
