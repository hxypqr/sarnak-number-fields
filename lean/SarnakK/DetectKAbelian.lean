module

public import SarnakK.DetectKLinearFactors

/-!
# Unconditional graph detection in filtration degree at most one

The proof uses repeated one-coordinate Fourier projections of the
averaged observable. A resonant integral row survives, and the kernel
of that row gives the required subgroup.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace Periodic
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

theorem integral_degree_one (e : Coordinates K) : IntegralCentralEstimate e 1 := by
  refine ⟨fun r => 1 + (8^r + 8^r),?_,fun _ => Nat.add_pos_left Nat.one_pos _,?_⟩
  · intro u hu
    have he := (TowerBound.const 8).variable_pow hu
    exact (TowerBound.const 1).add (he.add he)
  intro r M L hm hl X A hg hr g ψ m hs
  have hp : 0 < M := by omega
  apply CentralData.linear_factors hs hg (by omega) hr ((pow_pos hp _).trans_le hl)
  rw [pow_add,pow_one,pow_add,budget]
  exact Nat.mul_le_mul_right _ (by omega)

theorem integral_degree_zero (e : Coordinates K) : IntegralCentralEstimate e 0 := by
  refine ⟨fun _ => 1,fun _ _ => TowerBound.const 1,fun _ => Nat.one_pos,?_⟩
  intro _ _ _ _ _ X A
  exact ((A.positive A.j).not_ge (A.bound _)).elim

theorem graph_degree_one (e : Coordinates K) : Bundle.Flag.GraphDetection e 1 :=
  (integral_degree_one e).graphs

theorem graph_degree_zero (e : Coordinates K) : Bundle.Flag.GraphDetection e 0 :=
  (integral_degree_zero e).graphs

end SarnakK.PrimeTransfer.MarkWave
