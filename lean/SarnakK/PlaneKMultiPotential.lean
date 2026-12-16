module

public import SarnakK.PlaneKMultiLine

/-!
# Trimming short lines by a density potential

The penalty is the total relative size of the coordinate projections.
Deleting a nonempty line below the threshold strictly increases the
potential, while it cannot enlarge any other projection.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {X : Type} [Fintype X] {d : ℕ}
  {U W : Set (Fin (d+1) → X)} {τ : ℝ}

def activeLines (U : Set (Fin (d+1) → X)) (j : Fin (d+1)) : ℝ :=
  𝔼 b : Fin d → X, if (line U j b).Nonempty then (1:ℝ) else 0

theorem activeLines_mono (h : W ⊆ U) (j : Fin (d+1)) :
    activeLines W j ≤ activeLines U j := by
  refine Finset.expect_le_expect fun b _ => ?_
  by_cases hb : (line W j b).Nonempty
  · simp [hb,hb.mono (line_mono h _ _)]
  simp only [ite_eq_right hb]
  split <;> norm_num

def linePotential (τ : ℝ) (U : Set (Fin (d+1) → X)) : ℝ :=
  density U - τ * ∑ j, activeLines U j

theorem linePotential_split (τ : ℝ) (U : Set (Fin (d+1) → X)) (j : Fin (d+1)) :
    linePotential τ U =
      (𝔼 b, (density (line U j b) - τ * (if (line U j b).Nonempty then 1 else 0))) -
        τ * ∑ k ∈ Finset.univ.erase j, activeLines U k := by
  rw [linePotential,line_density _ j,← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    Finset.expect_sub_distrib,← Finset.mul_expect,mul_add,← sub_sub]
  rfl

theorem remove_short_line (ht : 0 ≤ τ) (j : Fin (d+1)) (b : Fin d → X)
    (hn : (line U j b).Nonempty) (hs : density (line U j b) < τ) :
    ∃ W ⊆ U, linePotential τ U < linePotential τ W := by
  let B (c : Fin d → X) : Set X := if c = b then ∅ else line U j c
  have hw : weave j B ⊆ U := by
    refine subset_of_lines j fun c => ?_
    rw [line_weave]
    by_cases h : c = b <;> simp [B,h]
  refine ⟨weave j B,hw,?_⟩
  rw [linePotential_split _ _ j,linePotential_split _ (weave j B) j]
  refine (sub_lt_sub_right ?_ _).trans_le (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun k _ => activeLines_mono hw k)) ht))
  have hh : density (line U j b) - τ * (if (line U j b).Nonempty then 1 else 0) <
      density (line (weave j B) j b) - τ *
        (if (line (weave j B) j b).Nonempty then 1 else 0) := by
    rw [line_weave,show B b = ∅ from ite_eq_left rfl,ite_eq_left hn]
    simp only [Set.not_nonempty_empty,ite_false,mul_zero,mul_one,sub_zero]
    exact (sub_neg.mpr hs).trans_le (density_nonneg _)
  refine Finset.expect_lt_expect (fun c _ => ?_) ⟨b,Finset.mem_univ b,hh⟩
  by_cases hc : c = b
  · subst c; exact hh.le
  rw [line_weave,show B c = _ from ite_eq_right hc]

end SarnakK.Hecke.CoordinateInverse.Derivative
