module

public import SarnakK.RowSignDyadic

/-!
# The four Gram families at two prescribed dyadic sides
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical BigOperators

def gramShift (P : ℕ) (a : Fin 4) := if a = 1 then bandIndex P else 0

theorem gramShift_mem (P : ℕ) (a : Fin 4) :
    gramShift P a = 0 ∨ gramShift P a = bandIndex P := by
  unfold gramShift
  split <;> simp

def gramLevel (P : ℕ) (a : Fin 4) :=
  if a = 2 then bandIndex P + (Nat.log 2 P + 1) else Nat.log 2 P + 1

theorem gram_top (P : ℕ) : (2:ℕ)^gramLevel P 2 = 2^bandIndex P * paddedSide P := by
  rw [gramLevel,ite_eq_left rfl,pow_add,paddedSide]

theorem gram_levels :
    ∀ᶠ P : ℕ in atTop, ∀ a : Fin 4, (2:ℕ)^gramLevel P a ∈ Set.Icc P (P^2) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),bandIndex_subpower 1 1 1] with P hp h a
  rw [pow_one,one_mul] at h
  have ht : (2:ℕ)^(bandIndex P + 1) ≤ P := by exact_mod_cast h
  have hu : 2^bandIndex P * paddedSide P ≤ P^2 := by
    refine (Nat.mul_le_mul_left _ (paddedSide_le hp)).trans ?_
    rw [← mul_assoc,← pow_succ,sq]
    exact Nat.mul_le_mul_right _ ht
  have hl := Nat.le_mul_of_pos_left (paddedSide P) (by positivity : 0 < (2:ℕ)^bandIndex P)
  by_cases ha : a = 2
  · subst a
    rw [gram_top]
    exact ⟨(paddedSide_ge P).trans hl,hu⟩
  rw [gramLevel,ite_eq_right ha]
  exact ⟨paddedSide_ge P,hl.trans hu⟩

theorem gram_clock {P : ℕ} (hp : 0 < P) :
    Tendsto (fun X : ℝ => (P:ℝ)*X / (paddedSide P:ℝ)) atTop atTop :=
  (tendsto_id.const_mul_atTop (Nat.cast_pos.mpr hp)).atTop_div_const
    (Nat.cast_pos.mpr (hp.trans_le (paddedSide_ge P)))

end SarnakK.WeightedDescent.Harmonic
