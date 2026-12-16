module

public import SarnakK.MarkWaveSubgroupModel

/-!
# Fundamental boxes in a scaled triangular lattice

Reduce the coordinates successively by integral multiples of the
chosen scale. Later reductions preserve all earlier coordinates.
The final representative is in the closed box of the same radius.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting
open NumberField Malcev
open scoped Classical BigOperators

variable {H I : Type} [Group H] [Fintype I] {Y : H ≃ (I → ℝ)} {t : ℕ}

namespace Triangular

omit [Fintype I] in
theorem axis_mem (Y : H ≃ (I → ℝ)) (t : ℕ) (z : ℤ) (i : I) :
    Y.symm (Pi.single i ((t:ℝ)*z)) ∈ scaledLattice Y t := by
  apply scaling_contains
  intro j
  rw [Y.apply_symm_apply,Pi.single_apply]
  by_cases h : j = i
  · exact ⟨z,by rw [ite_eq_left h]⟩
  exact ⟨0,by rw [ite_eq_right h,Int.cast_zero,mul_zero]⟩

theorem reduce_scalar (ht : 0 < t) (x : ℝ) : ∃ z : ℤ, |x + (t:ℝ)*z| ≤ t := by
  have ht' : (0:ℝ) < t := by positivity
  have ha := (le_div_iff₀ ht').mp (Int.floor_le (x/t))
  have hb := (div_lt_iff₀ ht').mp (Int.lt_floor_add_one (x/t))
  refine ⟨-⌊x/t⌋,?_⟩
  rw [Int.cast_neg,abs_le]
  constructor <;> linarith

variable (h : Triangular Y)

include h in
theorem partial_reps (ht : 0 < t) (x : H) (n : ℕ) (hn : n ≤ Fintype.card I) :
    ∃ a : H, ∃ z ∈ scaledLattice Y t, x = a*z ∧
      ∀ j, (h.order j).val < n → |Y a j| ≤ t := by
  induction n with
  | zero => exact ⟨x,1,Subgroup.one_mem _,(mul_one _).symm,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨a,z,hz,he,ha⟩ := ih (by omega)
    let i := h.order.symm ⟨n,hn⟩
    have hi : (h.order i).val = n := by simp only [i,Equiv.apply_symm_apply]
    obtain ⟨m,hm⟩ := reduce_scalar ht (Y a i)
    let g := Y.symm (Pi.single i ((t:ℝ)*m))
    have hg : g ∈ scaledLattice Y t := axis_mem _ _ _ _
    refine ⟨a*g,g⁻¹*z,Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hz,
      by rw [mul_assoc,mul_inv_cancel_left,he],?_⟩
    intro j hj
    have hji : h.order j ≤ h.order i := Fin.le_def.mpr (by omega)
    rw [show Y (a*g) j = _ from h.action a i _ j hji]
    by_cases hh : j = i
    · rwa [hh,Pi.single_eq_same]
    rw [Pi.single_eq_of_ne hh,add_zero]
    have hn' := ((h.order.injective.ne hh))
    exact ha j ((Fin.lt_def.mp (lt_of_le_of_ne hji hn')).trans_eq hi)

include h in
theorem reps (ht : 0 < t) (x : H) :
    ∃ a : H, ∃ z ∈ scaledLattice Y t, x = a*z ∧ ‖Y a‖ ≤ t := by
  obtain ⟨a,z,hz,he,ha⟩ := h.partial_reps ht x (Fintype.card I) le_rfl
  refine ⟨a,z,hz,he,(pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr ?_⟩
  intro i
  rw [Real.norm_eq_abs]
  exact ha i (h.order i).isLt

end Triangular
end SarnakK.PrimeTransfer.MarkWave.Lifting
