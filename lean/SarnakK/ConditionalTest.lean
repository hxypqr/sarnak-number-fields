module

public import Mathlib

/-!
# Conditional projection with a common dominating function

Pull the visible complex coefficients through conditional
expectation before applying Jensen. A countable dense subfamily
then gives a simultaneous bound for an arbitrary test set.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter TopologicalSpace
open scoped Classical

variable {X ι : Type} {m m₀ : MeasurableSpace X} {μ : Measure X}

theorem project_sum (s : Finset ι) (f d : ι → X → ℝ) (g : ι → X → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) μ)
    (hd : ∀ i ∈ s, d i =ᵐ[μ] μ[f i | m])
    (hg : ∀ i ∈ s, AEStronglyMeasurable[m] (g i) μ)
    (hi : ∀ i ∈ s, Integrable (f i • g i) μ) :
    (∑ i ∈ s, d i • g i) =ᵐ[μ] μ[∑ i ∈ s, f i • g i | m] := by
  refine EventuallyEq.trans ?_ (condExp_finsetSum (f := fun i => f i • g i) hi m).symm
  have he (i) (h : i ∈ s) : d i • g i =ᵐ[μ] μ[f i • g i | m] := by
    refine EventuallyEq.trans ?_
      (condExp_smul_of_aestronglyMeasurable_right (hf i h) (hi i h) (hg i h)).symm
    filter_upwards [hd i h] with x hx
    exact congrArg (fun a : ℝ => a • g i x) hx
  filter_upwards [(eventually_all_finset s).mpr he] with x hx
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i h => hx i h

theorem project_envelope (s : Finset ι) (f d : ι → X → ℝ) (g : ι → X → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) μ)
    (hd : ∀ i ∈ s, d i =ᵐ[μ] μ[f i | m])
    (hg : ∀ i ∈ s, AEStronglyMeasurable[m] (g i) μ)
    (hi : ∀ i ∈ s, Integrable (f i • g i) μ)
    {H : X → ℝ} (hH : Integrable H μ)
    (hb : ∀ᵐ x ∂μ, ‖∑ i ∈ s, f i x • g i x‖ ≤ H x) :
    ∀ᵐ x ∂μ, ‖∑ i ∈ s, d i x • g i x‖ ≤ μ[H | m] x := by
  have hs (v : X → ℝ) (w : X → ℂ) (x : X) : (v • w) x = v x • w x := rfl
  let F := ∑ i ∈ s, f i • g i
  have hF : Integrable F μ := integrable_finsetSum' s hi
  have ha : (fun x => ‖F x‖) ≤ᵐ[μ] H := by
    filter_upwards [hb] with x hx
    change ‖F x‖ ≤ H x
    simpa only [F,Finset.sum_apply,hs] using hx
  have hle := (norm_condExp_le (μ := μ) (m := m) F).trans (condExp_mono hF.norm hH ha)
  filter_upwards [project_sum s f d g hf hd hg hi,hle] with x hx hx'
  change ‖μ[F | m] x‖ ≤ μ[H | m] x at hx'
  unfold F at hx'
  rw [← hx] at hx'
  simpa only [Finset.sum_apply,hs] using hx'

theorem simultaneous_test {T : Type} [TopologicalSpace T] [SecondCountableTopology T]
    (S : Set T) (F : X → T → ℝ) (G : X → ℝ) (hc : ∀ x, Continuous (F x))
    (h : ∀ t ∈ S, ∀ᵐ x ∂μ, F x t ≤ G x) :
    ∀ᵐ x ∂μ, ∀ t ∈ S, F x t ≤ G x := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense S
  let _ := hD.to_subtype
  have he (t : ↥D) := h t.val.val t.val.property
  filter_upwards [ae_all_iff.mpr he] with x hx t ht
  have hs : D ⊆ {v : S | F x v.val ≤ G x} := fun v hv => hx ⟨v,hv⟩
  have hclosed : IsClosed {v : S | F x v.val ≤ G x} :=
    isClosed_le ((hc x).comp continuous_subtype_val) continuous_const
  exact closure_minimal hs hclosed (hd ⟨t,ht⟩)

end SarnakK.OrdinaryLaw
