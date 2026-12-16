module

public import SarnakK.SignBridgeSlidingAnchor

/-!
# Iteration for a separate sampling law controlling every subbox
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {A G : Type} [AddCommGroup A] [AddCommGroup G]
variable [Fintype G]
variable {B : Finset A} {H : AddSubgroup A} {ρ : A →+ G} {μ : Law G} {w : ℝ}

def Captures (B : Finset A) (ρ : A →+ G) (H : AddSubgroup A) (μ : Law G) (w : ℝ) : Prop :=
  0 ≤ w ∧ ∀ D ⊆ B, PreservesDiff D ρ → ∀ f : A → ℂ,
    w * restrictedCubeSum D [H] f / Fintype.card G ≤ mixed [μ] (extendZero D ρ f)

theorem Captures.mono (h : Captures B ρ H μ w) {D : Finset A} (hs : D ⊆ B) :
    Captures D ρ H μ w :=
  ⟨h.1,fun _ ht => h.2 _ (ht.trans hs)⟩

theorem Captures.tail (ha : Captures B ρ H μ w) (hB : PreservesDiff B ρ)
    (f : A → ℂ) (L : List (Law G)) :
    w * (∑ h ∈ cubeOffsets B H,
      mixed L (multiplicativeDiff (extendZero B ρ f) (ρ h))) ≤
        mixed (μ :: L) (extendZero B ρ f) := by
  induction L generalizing f with
  | nil =>
    refine le_trans ?_ (ha.2 B (Finset.Subset.refl _) hB f)
    rw [restrictedCubeSum_cons,mul_div_assoc,Finset.sum_div]
    refine le_of_eq (congrArg (w * ·) (Finset.sum_congr rfl fun h hh => ?_))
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

theorem Captures.repeated (ha : Captures B ρ H μ w) (hB : PreservesDiff B ρ)
    (f : A → ℂ) (n : ℕ) :
    (w)^n * restrictedCubeSum B (List.replicate n H) f /
       Fintype.card G ≤ mixed (List.replicate n μ) (extendZero B ρ f) := by
  have hw := ha.1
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


theorem Sliding.captures {C : Type} [AddCommGroup C] [Fintype C]
    {π : A →+ C} {ν : Law G} {d : ℕ} (hs : Sliding B ρ π μ ν d) :
    Captures B ρ π.ker ν (stepWeight μ d) :=
  ⟨by unfold stepWeight; positivity,fun _ ht => (hs.mono ht).lower⟩

end SarnakK.PrimeTransfer.MarkWave.Short
