module

public import SarnakK.CharBridgeSmoothCompose

/-! # Uniform calculus for the scaled transition zones -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Set Metric
open scoped Classical ContDiff

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Filter Topology

namespace PolySmooth

theorem comp_bounded [FiniteDimensional ℝ F]
    {f : ℕ → E → F} {g : F → G} (hf : PolySmooth f) (hg : ContDiff ℝ ∞ g)
    (hb : ∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, ∀ u x, ‖x‖ ≤ R → ‖f u x‖ ≤ B) :
    PolySmooth (fun u x => g (f u x)) := by
  refine hf.compose (fun _ => hg) ?_
  intro R hR n
  obtain ⟨B,h⟩ := hb R hR
  obtain ⟨A,hA,ha⟩ := bounded_jet hg (isCompact_closedBall (0:F) B) n
  refine ⟨A,hA,0,?_⟩
  intro u i hi x hx
  rw [pow_zero,mul_one]
  exact ha i hi _ (by rw [mem_closedBall,dist_zero_right]; exact h u x hx)

private theorem transition_bound (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ i : ℕ, i ≤ n → ∀ x : ℝ,
      ‖iteratedFDeriv ℝ i Real.smoothTransition x‖ ≤ A := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨A,hA,h⟩ := bounded_jet hs (isCompact_Icc (a := 0) (b := 1)) n
  refine ⟨A,hA,?_⟩
  intro i hi x
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · exact h i hi _ hx
  obtain ⟨c,hc⟩ : ∃ c : ℝ, Real.smoothTransition =ᶠ[𝓝 x] (fun _ => c) := by
    rw [Set.mem_Icc,not_and_or,not_le,not_le] at hx
    rcases hx with hx | hx
    · refine ⟨0,?_⟩
      filter_upwards [gt_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    · refine ⟨1,?_⟩
      filter_upwards [lt_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
  by_cases hi' : i = 0
  · rw [hi',norm_iteratedFDeriv_zero,Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans hA
  rw [(hc.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds,iteratedFDeriv_const_of_ne hi',
    Pi.zero_apply,norm_zero]
  exact zero_le_one.trans hA

theorem transition {f : ℕ → E → ℝ} (hf : PolySmooth f) :
    PolySmooth (fun u x => Real.smoothTransition (f u x)) := by
  refine hf.compose (fun _ => Real.smoothTransition.contDiff) ?_
  intro R _ n
  obtain ⟨A,hA,h⟩ := transition_bound n
  refine ⟨A,hA,0,?_⟩
  intro u i hi x _
  rw [pow_zero,mul_one]
  exact h i hi _

end PolySmooth
end SarnakK.Hecke