module

public import SarnakK.AnalyticKClassical

/-!
# From the completed Dedekind zeta package to the scalar equation

The input clauses are those of `NumberField.exists_completedDedekindZeta_package`,
Rogerhu12/hecke-seven-eighths, commit c77efa9237c4635ed61933fbca98722c359c984a,
`vendor/flt/FLTReuse/Mb863247be1ef9c3e.lean` 9–24. Its proof is
`P2MW.S_NumberField_exists_completedDedekindZeta_package.solution` in
`vendor/flt/FLTReuse/M84a19a4b46484342.lean` 7542–7564. Both statements
allow arbitrary number fields. We do not need the final lower growth
bound or the assertions about the endpoint values.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField InfinitePlace Complex Set Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- Logarithmic growth outside a fixed ball implies a global quadratic
exponential bound, including at the zeros of the entire function. -/
theorem QuadraticOrder.of_log_order {ξ : ℂ → ℂ} (hd : Continuous ξ)
    (hg : ∃ C : ℝ, ∀ s : ℂ, 2 ≤ ‖s‖ → Real.log ‖ξ s‖ ≤ C * ‖s‖ * Real.log ‖s‖) :
    QuadraticOrder ξ := by
  obtain ⟨C,h⟩ := hg
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn
    hd.continuousOn
  let B := max 0 (max C A)
  have hb : 0 ≤ B := le_max_left _ _
  have hc : C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have ha : A ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,hb,fun s => ?_⟩
  by_cases hs : 2 ≤ ‖s‖
  · by_cases hz : ξ s = 0
    · rw [hz,norm_zero]
      positivity
    rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)]
    refine (h s hs).trans ?_
    calc
      C * ‖s‖ * Real.log ‖s‖ ≤ B * ‖s‖ * Real.log ‖s‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
          (Real.log_nonneg (by linarith))
      _ ≤ B * ‖s‖ * ‖s‖ := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (show 0 < ‖s‖ by linarith)]) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc,← sq]
        exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg s]) hb
  have hx := hA s (by rw [Metric.mem_closedBall,dist_zero_right]; exact (not_le.mp hs).le)
  refine (hx.trans ha).trans ((le_mul_of_one_le_right hb (one_le_pow₀
    (by simp : (1:ℝ) ≤ 1+‖s‖) (n:=2))).trans ?_)
  linarith [Real.add_one_le_exp (B*(1+‖s‖)^2)]

theorem DedekindEquation.of_log_order (Λ ξ : ℂ → ℂ)
    (hr : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → Λ (1-s) = Λ s)
    (hs : ∀ s : ℂ, 1 < s.re → Λ s =
      ((|discr K| : ℤ) : ℂ) ^ (s/2) * Gammaℝ s ^ nrRealPlaces K *
        Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s)
    (hd : Differentiable ℂ ξ)
    (hξ : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → ξ s = s * (s-1) * Λ s)
    (hg : ∃ C : ℝ, ∀ s : ℂ, 2 ≤ ‖s‖ → Real.log ‖ξ s‖ ≤ C * ‖s‖ * Real.log ‖s‖) :
    DedekindEquation K := by
  have h₀ (s : ℂ) (hz : 1 < s.re) : s ≠ 0 ∧ s ≠ 1 := by
    constructor <;> intro e <;> norm_num [e] at hz
  refine ⟨ξ,hd,.of_log_order hd.continuous hg,?_,?_⟩
  · have ha : AnalyticOnNhd ℂ (fun s : ℂ => ξ (1-s)) univ :=
      fun _ _ => (hd.comp (differentiable_const _ |>.sub differentiable_id)).analyticAt _
    have hb : AnalyticOnNhd ℂ ξ univ := fun z _ => hd.analyticAt z
    have hu : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    have he : (fun s : ℂ => ξ (1-s)) =ᶠ[𝓝 2] ξ := by
      filter_upwards [hu] with s hz
      obtain ⟨h0,h1⟩ := h₀ s hz
      rw [hξ (1-s) (sub_ne_zero.mpr h1.symm) (by simpa using h0),hξ s h0 h1,hr s h0 h1]
      ring
    exact congrFun (ha.eq_of_eventuallyEq hb he)
  intro s hz
  obtain ⟨h0,h1⟩ := h₀ s hz
  rw [hξ s h0 h1,hs s hz,← Int.cast_natCast (R:=ℂ) (discr K).natAbs,Int.natCast_natAbs]
  ring

end SarnakK.Hecke
