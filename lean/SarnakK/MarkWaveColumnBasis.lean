module

public import SarnakK.MarkWaveRowBasis

/-!
# A rational basis compatible with a weighted coordinate flag
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open Submodule Matrix Hecke
open scoped Classical BigOperators

variable {I J : Type} [Fintype J] {b : ℕ}
    {A : Matrix I J ℚ} {w : I → ℕ}

def basisCost (b : ℕ) := matrixCost (b+inverseCost b)

theorem basisCost_tower {b : ℕ → ℕ} (hb : TowerBound b) :
    TowerBound (fun n => basisCost (b n)) :=
  matrixCost_tower (hb.add (inverseCost_tower hb))

theorem le_basisCost (b : ℕ) : b ≤ basisCost b :=
  (Nat.le_add_right _ _).trans (le_matrixCost _)

structure ColumnBasis (A : Matrix I J ℚ) (w : I → ℕ) (b : ℕ) where
  axes : Finset I
  P : Matrix I ↥axes ℚ
  R : Matrix J ↥axes ℚ
  size : MatrixSize b P
  bound : MatrixSize b R
  relate : P = A*R
  pivot : ∀ x (j : ↥axes), (realRows P *ᵥ x) j.val = x j
  extract : ∀ x, realRows R *ᵥ (fun j => (realRows A *ᵥ x) j.val) = x
  low : ∀ i (j : ↥axes), w i < w j.val → P i j = 0

namespace ColumnBasis

theorem exists_basis [Fintype I] (w : I → ℕ) (h : MatrixSize b A) (hi : Fintype.card I ≤ b)
    (ha : Function.Injective (realRows A).mulVec) : Nonempty (ColumnBasis A w (basisCost b)) := by
  have hj : Fintype.card J ≤ b := by
    have hh := (Matrix.mulVec_injective_iff.mp ha).fintype_card_le_finrank
    rw [Module.finrank_pi] at hh
    exact hh.trans hi
  obtain ⟨t,R,hR,he,hp,hl⟩ := pivot_inverse w h hi ha
  have hu : b ≤ b+inverseCost b := Nat.le_add_right _ _
  have hv : inverseCost b ≤ b+inverseCost b := Nat.le_add_left _ _
  exact ⟨⟨t,_,R,(h.mono hu).mul (hR.mono hv) (hj.trans hu),
    hR.mono (hv.trans (le_matrixCost _)),rfl,hp,he,hl⟩⟩

variable (C : ColumnBasis A w b)

theorem recover (x : J → ℝ) :
    realRows C.P *ᵥ (fun j => (realRows A *ᵥ x) j.val) = realRows A *ᵥ x := by
  rw [C.relate,realRows_mul,← Matrix.mulVec_mulVec,C.extract]

theorem read (x : ↥C.axes → ℝ) :
    realRows C.P *ᵥ x = realRows A *ᵥ (realRows C.R *ᵥ x) := by
  rw [C.relate,realRows_mul,Matrix.mulVec_mulVec]

theorem pivot_entry (i j : ↥C.axes) : C.P i.val j = if i = j then 1 else 0 := by
  have hh := C.pivot (Pi.single j 1) i
  rw [Matrix.mulVec_single_one,Pi.single_apply] at hh
  change (C.P i.val j : ℝ) = _ at hh
  split_ifs at hh ⊢ <;> exact_mod_cast hh

end ColumnBasis
end SarnakK.PrimeTransfer.MarkWave
