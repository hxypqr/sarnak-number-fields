module

public import SarnakK.RealizeKComplexity

/-!
# Complexity of the order-three argument

The rank, the sample sizes and the reciprocal symmetry tolerance
are polynomial in the inverse uniformity threshold. The reciprocal
Bohr radius and the final correlation cost are single exponential.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Cost
open scoped Classical

def power (z : ℕ) := (4*z)^8
def energy (z : ℕ) := (2*power z)^8
def subset (z : ℕ) := (((2^45 * energy z ^ 19) * (8*energy z))^13+1)^coverPrice 6 *
  (8*energy z)
def signal (z : ℕ) := subset z * (2*power z)
def rows (z : ℕ) := 4*signal z^4
def rank (z : ℕ) := 8*subset z^3 + rows z + 1
def tolerance (z : ℕ) := 4*(rank z)^2*signal z
def steps (z : ℕ) := 8*signal z^4*tolerance z
def wave (z : ℕ) := 16*3200^(6*rank z)
def radius (z : ℕ) := 16*rows z*steps z + 2*(8*wave z+1)*tolerance z
def inner (z : ℕ) := 64+32*signal z+8*9^(rank z)*radius z
def total (z : ℕ) := 4+rank z+(100*inner z)^(2*rank z)*(2*signal z)

theorem power_small : Small power := ((Small.const 4).mul Small.param).pow 8
theorem energy_small : Small energy := ((Small.const 2).mul power_small).pow 8

theorem subset_small : Small subset := by
  have h := (Small.const 8).mul energy_small
  have k := ((Small.const (2^45)).mul (energy_small.pow 19)).mul h
  exact (((k.pow 13).add (Small.const 1)).pow (coverPrice 6)).mul h

theorem signal_small : Small signal := subset_small.mul ((Small.const 2).mul power_small)
theorem rows_small : Small rows := (Small.const 4).mul (signal_small.pow 4)
theorem rank_small : Small rank :=
  (((Small.const 8).mul (subset_small.pow 3)).add rows_small).add (Small.const 1)
theorem tolerance_small : Small tolerance :=
  ((Small.const 4).mul (rank_small.pow 2)).mul signal_small
theorem steps_small : Small steps :=
  ((Small.const 8).mul (signal_small.pow 4)).mul tolerance_small

theorem wave_single : Single wave :=
  (Small.const 16).single.mul ((Small.const 3200).single.pow ((Small.const 6).mul rank_small))

theorem radius_single : Single radius := by
  have h := (((Small.const 16).mul rows_small).mul steps_small).single
  have k := ((Small.const 8).single.mul wave_single).add (Small.const 1).single
  exact h.add (((Small.const 2).single.mul k).mul tolerance_small.single)

theorem inner_single : Single inner := by
  have h := ((Small.const 64).add ((Small.const 32).mul signal_small)).single
  have k := (Small.const 8).single.mul ((Small.const 9).single.pow rank_small)
  exact h.add (k.mul radius_single)

theorem total_single : Single total := by
  have h := ((Small.const 100).single.mul inner_single).pow ((Small.const 2).mul rank_small)
  exact ((Small.const 4).add rank_small).single.add
    (h.mul ((Small.const 2).mul signal_small).single)

end SarnakK.Hecke.CoordinateInverse.Derivative.Cost
