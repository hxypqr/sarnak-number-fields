module

public import SarnakK.RealizeKPairLog
public import SarnakK.GraphTable

/-!
# Clearing generators of the logarithmic plane column by column

Clearing each column separately costs just one power of the height
per ambient coordinate. The image and linear independence are
unchanged. This bound will be used at fixed dimension.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev Matrix
open scoped Classical BigOperators

variable {I L : Type} [Fintype I] {B : ℕ}

def columnDen (A : Matrix I L ℚ) (j : L) : ℕ := ∏ i, (A i j).den

theorem columnDen_pos (A : Matrix I L ℚ) (j : L) : 0 < columnDen A j :=
  Finset.prod_pos fun _ _ => Rat.den_pos _

theorem columnDen_le {A : Matrix I L ℚ} (h : MatrixSize B A) (j : L) :
    columnDen A j ≤ B^(Fintype.card I) := by
  refine (Finset.prod_le_prod (fun i _ => (h i j).2)).trans ?_
  rw [Finset.prod_const,Finset.card_univ]

theorem column_integer {A : Matrix I L ℚ} (h : MatrixSize B A) (i : I) (j : L) :
    ∃ z : ℤ, z.natAbs ≤ B^(Fintype.card I+1) ∧
      (z:ℝ) = (A i j:ℝ) * columnDen A j := by
  let q := A i j
  have hd : q.den ∣ columnDen A j :=
    Finset.dvd_prod_of_mem (fun l => (A l j).den) (Finset.mem_univ i)
  let k := columnDen A j / q.den
  refine ⟨(k:ℤ)*q.num,?_,?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_natCast,pow_succ]
    exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans (columnDen_le h j)) (h i j).1
  have he : (k:ℚ) * q.num = q * columnDen A j := by
    rw [← q.den_mul_eq_num,← mul_assoc,← Nat.cast_mul,show k*q.den = _ from Nat.div_mul_cancel hd,
      mul_comm]
  simpa only [map_mul,map_natCast,map_intCast,Int.cast_mul,Int.cast_natCast,
    Rat.coe_castHom,q] using congrArg (Rat.castHom ℝ) he

def integerRows (A : Matrix I L ℤ) : Matrix I L ℝ :=
  Matrix.of fun i j => (A i j:ℝ)

omit [Fintype I] in
theorem integerRows_apply (A : Matrix I L ℤ) (i : I) (j : L) :
    integerRows A i j = (A i j:ℝ) := rfl

theorem integer_basis [Fintype L] {A : Matrix I L ℚ}
    (h : MatrixSize B A) (hi : Function.Injective (realRows A).mulVec) :
    ∃ Y : Matrix I L ℤ, (∀ i j, (Y i j).natAbs ≤ B^(Fintype.card I+1)) ∧
      Function.Injective (integerRows Y).mulVec ∧
      Set.range (integerRows Y).mulVec = Set.range (realRows A).mulVec := by
  choose z hz he using column_integer h
  let Y := Matrix.of z
  let f (x : L → ℝ) := fun j => (columnDen A j:ℝ)*x j
  have hf (j) : (columnDen A j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (columnDen_pos A j).ne'
  have hm (x : L → ℝ) : integerRows Y *ᵥ x = realRows A *ᵥ f x := by
    funext i
    change (∑ j, (z i j:ℝ) * x j) = ∑ j, (A i j:ℝ) * f x j
    exact Finset.sum_congr rfl fun j _ => by rw [he,mul_assoc]
  refine ⟨Y,hz,?_,?_⟩
  · intro x y hxy
    rw [hm,hm] at hxy
    exact funext fun j => mul_left_cancel₀ (hf j) (congrFun (hi hxy) j)
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(hm x).symm⟩
  rintro ⟨x,rfl⟩
  let u (j) := x j / (columnDen A j:ℝ)
  have hu : f u = x := funext fun j => mul_div_cancel₀ _ (hf j)
  exact ⟨u,by rw [hm,hu]⟩

theorem integer_plane {V : Set (I → ℝ)} (h : PlaneHeight B V) :
    ∃ (L : Type) (_ : Fintype L) (Y : Matrix I L ℤ),
      (∀ i j, (Y i j).natAbs ≤ B^(Fintype.card I+1)) ∧
      Function.Injective (integerRows Y).mulVec ∧ V = Set.range (integerRows Y).mulVec := by
  obtain ⟨L,_,A,hA,hi,he⟩ := h.basis
  obtain ⟨Y,hY,hi',he'⟩ := integer_basis hA hi
  exact ⟨L,inferInstance,Y,hY,hi',he.trans he'.symm⟩

end SarnakK.PrimeTransfer.MarkWave.NilPair
