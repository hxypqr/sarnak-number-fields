module

public import SarnakK.SignBridgeEdgeLaw

/-!
# Replacing a repeated sample by the exact unnormalized cube sum
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {A C G : Type} [AddCommGroup A] [AddCommGroup C] [AddCommGroup G]
variable [Fintype G] [Fintype C]
variable {B : Finset A} {π : A →+ C} {ρ : A →+ G} {μ : Law G} {d : ℕ}

theorem Anchored.tail (ha : Anchored B ρ π μ d) (hB : PreservesDiff B ρ)
    (f : A → ℂ) (L : List (Law G)) :
    stepWeight μ d * (∑ h ∈ cubeOffsets B π.ker,
      mixed L (multiplicativeDiff (extendZero B ρ f) (ρ h))) ≤
        mixed (μ :: L) (extendZero B ρ f) := by
  induction L generalizing f with
  | nil =>
    refine le_trans ?_ (ha.lower hB f)
    rw [restrictedCubeSum_cons,mul_div_assoc,Finset.sum_div]
    refine le_of_eq (congrArg (stepWeight μ d * ·) (Finset.sum_congr rfl fun h hh => ?_))
    rw [edge_embed hB f h ((mem_cubeOffsets _ _ _).mp hh).1,mixed_nil,uniform_avg,
      Fintype.expect_eq_sum_div_card,restrictedCubeSum_nil,← Complex.re_sum,
      extendZero_sum (preserves_edge hB h)]
  | cons ν L ih =>
    rw [mixed_perm (List.Perm.swap ν μ L),mixed_cons]
    conv_lhs => simp only [mixed_cons,vdiff_mul_comm]
    rw [Law.sum]
    have hm {α : Type} (θ : Law α) (F : α → ℝ) (x : ℝ) :
        x * θ.avg F = θ.avg (fun i => x * F i) := by simp only [Law.avg,Finset.mul_expect]
    rw [hm]
    refine Law.mono _ (fun h => ?_)
    obtain ⟨g,hg⟩ := vdiff_embed hB f h
    rw [hg]
    exact ih g

theorem Anchored.repeated (ha : Anchored B ρ π μ d) (hB : PreservesDiff B ρ)
    (f : A → ℂ) (n : ℕ) :
    (stepWeight μ d)^n * restrictedCubeSum B (List.replicate n π.ker) f /
       Fintype.card G ≤ mixed (List.replicate n μ) (extendZero B ρ f) := by
  have hw : 0 ≤ stepWeight μ d := by unfold stepWeight; positivity
  induction n generalizing B f with
  | zero =>
    rw [pow_zero,one_mul,List.replicate_zero,List.replicate_zero,restrictedCubeSum_nil,
      mixed_nil,uniform_avg,Fintype.expect_eq_sum_div_card,← Complex.re_sum,extendZero_sum hB]
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,restrictedCubeSum_cons,pow_succ',
      mul_assoc,mul_div_assoc,Finset.mul_sum,Finset.sum_div]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh => ?_) hw)
      (ha.tail hB f _)
    rw [edge_embed hB f h ((mem_cubeOffsets _ _ _).mp hh).1]
    exact ih (ha.mono fun _ hx => (mem_cubeEdge _ _ _ |>.mp hx).1)
      (preserves_edge hB _) _

end SarnakK.DifferenceLaw
