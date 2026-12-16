module

public import SarnakK.MarkWaveDualRows

/-!
# Bounded changes of coordinates by square-zero matrices
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open Matrix
open scoped Classical BigOperators

variable {I J : Type} [Fintype J] [DecidableEq J] {b : ℕ}

omit [Fintype J] in
theorem realRows_one : realRows (1 : Matrix J J ℚ) = 1 := by
  ext i j
  rw [realRows_apply,Matrix.one_apply,Matrix.one_apply]
  split <;> simp

omit [Fintype J] in
theorem MatrixSize.change {A : Matrix J J ℚ} (h : MatrixSize b A) (hb : 0 < b)
    (ha : ∀ j, A j j = 0) : MatrixSize b (1+A) ∧ MatrixSize b (1-A) := by
  have hb' : 1 ≤ b := hb
  constructor
  · intro i j
    by_cases he : i = j
    · subst i
      simp [ha,hb']
    simpa [Matrix.one_apply,he] using h i j
  intro i j
  by_cases he : i = j
  · subst i
    simp [ha,hb']
  simpa [Matrix.one_apply,he,Rat.den_neg_eq_den,Rat.num_neg_eq_neg_num] using h i j

namespace DualRows

variable {w : J → ℕ} {Q : Matrix I J ℚ} (C : DualRows Q w b)

def extra : Matrix J J ℚ := Matrix.of fun i j =>
  if h : i ∈ C.axes then if j ∈ C.axes then 0 else C.P j ⟨i,h⟩ else 0

theorem nil : C.extra*C.extra = 0 := by
  ext i j
  rw [mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l ∈ C.axes <;> simp [extra,hl]

theorem diag (j : J) : C.extra j j = 0 := by
  by_cases hj : j ∈ C.axes <;> simp [extra,hj]

theorem inc_dec : (1+C.extra)*(1-C.extra) = 1 := by
  rw [mul_sub,mul_one,add_mul,one_mul,C.nil,add_zero,add_sub_cancel_right]

theorem dec_inc : (1-C.extra)*(1+C.extra) = 1 := by
  rw [mul_add,mul_one,sub_mul,one_mul,C.nil,sub_zero,sub_add_cancel]

theorem extra_size (hb : 0 < b) : MatrixSize b C.extra := by
  have hb' : 1 ≤ b := hb
  intro i j
  by_cases hi : i ∈ C.axes
  · by_cases hj : j ∈ C.axes
    · simp [extra,hi,hj,hb']
    simpa [extra,hi,hj] using C.size j ⟨i,hi⟩
  simp [extra,hi,hb']

theorem extra_low (i j : J) (h : w i < w j) : C.extra i j = 0 := by
  by_cases hi : i ∈ C.axes
  · simp [extra,hi,C.high j ⟨i,hi⟩ h]
  simp [extra,hi]

theorem low (i j : J) (h : w i < w j) : (1+C.extra) i j = 0 ∧ (1-C.extra) i j = 0 := by
  have he : i ≠ j := fun he => (ne_of_lt h) (congrArg w he)
  simp [he,C.extra_low i j h]

theorem row (i : ↥C.axes) (j : J) : (1+C.extra) i.val j = C.P j i := by
  by_cases hj : j ∈ C.axes
  · have hh := C.unit ⟨j,hj⟩ i
    rw [Matrix.add_apply,hh,Matrix.one_apply]
    simp only [extra,of_apply,dite_eq_left i.property,ite_eq_left hj,add_zero]
    simp only [Subtype.ext_iff,eq_comm]
  have hn : i.val ≠ j := fun h => hj (h ▸ i.property)
  simp [extra,i.property,hj,hn]

end DualRows
end SarnakK.PrimeTransfer.MarkWave
