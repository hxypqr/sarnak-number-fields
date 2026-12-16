module

public import SarnakK.PlaneKCubicTri
public import SarnakK.MatrixHeight

/-!
# Integral orthogonal projection onto the kernel of short rows

The Gram adjugate gives a common integer scale and keeps track of
the integer displacement on vectors pairing integrally with the rows.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic.Obstruction
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
open _root_.SarnakK.Hecke.CoordinateInverse.Cubic (Tri whole integralPart)

variable {G : Type} [AddCommGroup G] [Fintype G] {r k : ℕ}
  {χ : Fin r → AddChar G ℂ}

open Matrix
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def realMat {α β : Type} (A : Matrix α β ℤ) : Matrix α β ℝ :=
  A.map (Int.castRingHom ℝ)

theorem realMat_apply {α β : Type} (A : Matrix α β ℤ) (i j) :
    realMat A i j = (A i j:ℝ) := rfl

theorem realMat_transpose {α β : Type} (A : Matrix α β ℤ) :
    realMat Aᵀ = (realMat A)ᵀ := rfl

theorem realMat_mul {α β γ : Type} [Fintype β]
    (A : Matrix α β ℤ) (B : Matrix β γ ℤ) :
    realMat (A*B) = realMat A * realMat B := by
  ext i j
  simp only [realMat_apply,mul_apply,Int.cast_sum,Int.cast_mul]

def gram (M : Matrix ι (Fin r) ℤ) := M * Mᵀ

def cancelRows (M : Matrix ι (Fin r) ℤ) := Mᵀ * (gram M).adjugate

def project (M : Matrix ι (Fin r) ℤ) : V r →ₗ[ℝ] V r :=
  ((gram M).det:ℝ) • LinearMap.id -
    (realMat (cancelRows M)).mulVecLin.comp (realMat M).mulVecLin

theorem gram_ne (M : Matrix ι (Fin r) ℤ) (h : LinearIndependent ℝ (realMat M).row) :
    (gram M).det ≠ 0 := by
  have hm : Function.Injective (realMat M).vecMul := vecMul_injective_iff.mpr h
  have he := (PosDef.mul_conjTranspose_self _ hm).det_pos.ne'
  have he' : (realMat (gram M)).det ≠ 0 := by
    simpa only [gram,realMat_mul,realMat_transpose,conjTranspose_eq_transpose_of_trivial] using he
  change ((Int.castRingHom ℝ).mapMatrix (gram M)).det ≠ 0 at he'
  rw [← RingHom.map_det] at he'
  exact fun hz => he' (by rw [hz,map_zero])

theorem project_apply (M : Matrix ι (Fin r) ℤ) (v : V r) :
    project M v = ((gram M).det:ℝ) • v -
      realMat (cancelRows M) *ᵥ (realMat M *ᵥ v) := rfl

theorem project_kernel (M : Matrix ι (Fin r) ℤ) (v : V r) :
    realMat M *ᵥ project M v = 0 := by
  have he : realMat M * realMat (cancelRows M) = ((gram M).det:ℝ) • (1 : Matrix ι ι ℝ) := by
    rw [← realMat_mul,cancelRows,← Matrix.mul_assoc]
    change realMat (gram M * (gram M).adjugate) = _
    rw [Matrix.mul_adjugate]
    ext i j
    simp only [realMat_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_mul,one_apply]
    split <;> simp
  rw [project_apply,mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,he,
    Matrix.smul_mulVec,one_mulVec,sub_self]

theorem project_fixed (M : Matrix ι (Fin r) ℤ) {v : V r} (h : realMat M *ᵥ v = 0) :
    project M v = ((gram M).det:ℝ) • v := by
  rw [project_apply,h,mulVec_zero,sub_zero]

theorem project_integral (M : Matrix ι (Fin r) ℤ) {v : V r}
    (h : ∀ i, whole ((realMat M *ᵥ v) i)) (j : Fin r) :
    whole (project M v j - (gram M).det * v j) := by
  unfold whole at h
  choose a ha using h
  refine ⟨-∑ i, cancelRows M j i * a i,?_⟩
  rw [project_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_right_comm,sub_self,zero_sub]
  simp only [mulVec,dotProduct,realMat_apply,Int.cast_neg,Int.cast_sum,Int.cast_mul]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => congrArg _ (ha i))

end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic.Obstruction
