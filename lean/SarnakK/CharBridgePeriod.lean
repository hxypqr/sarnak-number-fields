module

public import SarnakK.CharBridgeBand

/-! # Independent logarithmic periods at the infinite places -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField.mixedEmbedding
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

structure ArchPeriod (K : Type) [Field K] [NumberField K] where
  step : ℝ
  pos : 0 < step

omit [NumberField K] in
def expVector (s : InfinitePlace K → ℝ) : V :=
  (fun v => Real.exp (s v.val),fun v => (Real.exp (s v.val):ℂ))

omit [NumberField K] in
theorem expVector_zero : expVector (0 : InfinitePlace K → ℝ) = 1 := by
  ext v <;> simp [expVector]

omit [NumberField K] in
theorem expVector_add (s t : InfinitePlace K → ℝ) :
    expVector (s+t) = expVector s * expVector t := by
  ext v <;> simp [expVector,Real.exp_add]

omit [NumberField K] in
theorem expVector_norm (s : InfinitePlace K → ℝ) (v : InfinitePlace K) :
    normAtPlace v (expVector s) = Real.exp (s v) := by
  rw [normAtPlace,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk]
  split <;> simp [expVector,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

omit [NumberField K] in
theorem unitPlace_pos (x : Vˣ) (v : InfinitePlace K) : 0 < normAtPlace v x.val :=
  lt_of_le_of_ne (normAtPlace_nonneg _ _) (IsUnit.ne_zero (x.isUnit.map (normAtPlace v))).symm

omit [NumberField K] in
theorem unitPlace_inv (x : Vˣ) (v : InfinitePlace K) :
    normAtPlace v (x⁻¹).val = (normAtPlace v x.val)⁻¹ := by
  have h := congrArg (normAtPlace v) x.val_inv
  rw [map_mul,map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

namespace ArchPeriod
variable (R : ArchPeriod K)

def cell (z : InfinitePlace K → ℤ) : Vˣ :=
  let s := fun v => (z v:ℝ) * R.step
  ⟨expVector s,expVector (-s),by rw [← expVector_add,add_neg_cancel,expVector_zero],
    by rw [← expVector_add,neg_add_cancel,expVector_zero]⟩

theorem cell_norm (z : InfinitePlace K → ℤ) (v : InfinitePlace K) :
    normAtPlace v (R.cell z).val = Real.exp ((z v:ℝ) * R.step) :=
  expVector_norm (fun w => (z w:ℝ) * R.step) v

theorem cell_zero : R.cell 0 = 1 := by
  apply Units.ext
  change expVector (fun v : InfinitePlace K => (((0 : InfinitePlace K → ℤ) v):ℝ) * R.step) = 1
  simp only [Pi.zero_apply,Int.cast_zero,zero_mul]
  exact expVector_zero

theorem cell_add (z w : InfinitePlace K → ℤ) : R.cell (z+w) = R.cell z * R.cell w := by
  apply Units.ext
  change expVector (fun v => ((z+w) v:ℝ) * R.step) =
    expVector (fun v => (z v:ℝ)*R.step) * expVector (fun v => (w v:ℝ)*R.step)
  rw [← expVector_add]
  congr 1
  ext
  simp [add_mul]

def periods : Subgroup Vˣ where
  carrier := range R.cell
  one_mem' := ⟨0,R.cell_zero⟩
  mul_mem' := by
    rintro _ _ ⟨z,rfl⟩ ⟨w,rfl⟩
    exact ⟨z+w,R.cell_add _ _⟩
  inv_mem' := by
    rintro _ ⟨z,rfl⟩
    exact ⟨-z,eq_inv_of_mul_eq_one_left (by rw [← R.cell_add,neg_add_cancel,R.cell_zero])⟩

abbrev Torus := Vˣ ⧸ R.periods

def project : Vˣ →ₜ* R.Torus :=
  ⟨QuotientGroup.mk' R.periods,QuotientGroup.continuous_mk⟩

end ArchPeriod
end SarnakK.PrimeTransfer
