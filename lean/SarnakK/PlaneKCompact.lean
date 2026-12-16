module

public import SarnakK.PlaneKTransform
public import SarnakK.PlaneKCorrected

/-!
# Uniform gradient jets for smooth maps with compact parameters
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped Classical BigOperators ContDiff
variable {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → (ι → ℝ) → ℝ}

theorem axisDiff_param (hf : ContDiff ℝ ∞ (Function.uncurry F)) (i : ι) :
    ContDiff ℝ ∞ (Function.uncurry fun a => axisDiff i (F a)) := by
  let f := fun x : E × (ι → ℝ) => F x.1
  have h : ContDiff ℝ ∞ (Function.uncurry f) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact h.fderiv_apply contDiff_snd contDiff_const (by simp)

theorem ordered_param (hf : ContDiff ℝ ∞ (Function.uncurry F)) (n : ℕ)
    (α : Fin n → ι) :
    ContDiff ℝ ∞ (Function.uncurry fun a => ordered (F a) n α) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact axisDiff_param (ih (Fin.tail α)) (α 0)

theorem compact_jets [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ (Function.uncurry F))
    (L : ℝ) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a, ‖a‖ ≤ L → ∀ i n, n ≤ d → ∀ α u, ‖u‖ ≤ L →
      |gradientJet (F a) i n α u| ≤ C := by
  let Ω := ι × (Σ n : Fin (d+1), Fin n.val → ι)
  let g (x : E × (ι → ℝ)) (j : Ω) :=
    gradientJet (F x.1) j.1 j.2.1.val j.2.2 x.2
  have hg : Continuous g := continuous_pi fun j =>
    (ordered_param (axisDiff_param hf j.1) _ j.2.2).continuous
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E × (ι → ℝ)) L).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro a ha i n hn α u hu
  let j : Ω := (i,⟨⟨n,by omega⟩,α⟩)
  have hm : (a,u) ∈ Metric.closedBall (0 : E × (ι → ℝ)) L := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le ha hu
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (g (a,u)) j).trans ((hC _ hm).trans (le_max_right _ _))

end SarnakK.Flatten
