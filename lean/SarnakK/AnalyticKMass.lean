module

public import SarnakK.AnalyticKMassKernel

/-!
# Normalization of the untwisted main term

Combining the class number formula with the covolume of the integer
lattice gives the main term in the measure used for lattice counting.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory Set NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone NumberField.Units
open scoped Classical ENNReal NNReal Pointwise

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

theorem mass_class_formula (K : Type) [Field K] [NumberField K] :
    dedekindZeta_residue K * ZLattice.covolume (mixedEmbedding.integerLattice K) *
        (torsionOrder K : ℝ) = volume.real (normLeOne K) * (classNumber K : ℝ) := by
  have hw : (torsionOrder K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hd : Real.sqrt |(discr K : ℝ)| ≠ 0 :=
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  rw [dedekindZeta_residue_def,mixedEmbedding.covolume_integerLattice,mass_normLeOne_real,
    mul_pow,inv_pow]
  field_simp
  <;> ring

theorem untwisted_mass [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (W : C(V, ℂ)) (hW : HasCompactSupport W)
    (hs : ∀ x, mixedEmbedding.norm x = 0 → W x = 0) :
    mellin (radialCoeff μ 1 W hW 1) 1 / (Fintype.card (ClassGroup (𝓞 K)) : ℂ) =
      (dedekindZeta_residue K : ℂ)⁻¹ * (∫ x, W x) /
        (ZLattice.covolume (mixedEmbedding.integerLattice K) : ℂ) := by
  have hclass := congrArg Complex.ofReal (mass_class_formula K)
  push_cast at hclass
  have hm := mass_mellin_cone μ W hW hs
  have hw : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hh : (classNumber K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (classNumber_ne_zero K)
  have hd : (dedekindZeta_residue K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  have hv : (ZLattice.covolume (mixedEmbedding.integerLattice K) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    rw [mixedEmbedding.covolume_integerLattice]
    exact mul_ne_zero (by positivity)
      (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  let M := mellin (radialCoeff μ 1 W hW 1) 1
  let D := (dedekindZeta_residue K : ℂ)
  let L := (ZLattice.covolume (mixedEmbedding.integerLattice K) : ℂ)
  change D * L * (torsionOrder K : ℂ) = _ at hclass
  change (volume.real (normLeOne K) : ℂ) * M = _ at hm
  change M / (classNumber K : ℂ) = D⁻¹ * (∫ x, W x) / L
  rw [← div_eq_inv_mul,div_div,div_eq_div_iff hh (mul_ne_zero hd hv)]
  apply mul_left_cancel₀ hw
  calc
    _ = D * L * (torsionOrder K : ℂ) * M := by ring
    _ = (volume.real (normLeOne K) : ℂ) * (classNumber K : ℂ) * M := by rw [hclass]
    _ = ((volume.real (normLeOne K) : ℂ) * M) * (classNumber K : ℂ) := by ring
    _ = _ := by rw [hm]; ring

end SarnakK.Hecke

