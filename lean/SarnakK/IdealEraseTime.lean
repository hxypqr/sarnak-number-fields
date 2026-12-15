module

public import SarnakK.IdealErase

/-!
# Time-dependent dictionaries for deletion of ideal marks

Condition on time first. For each time the list is fixed before the
residues are drawn. The winning entry may depend on all the residues.
Since every sequence of choices of time gives the same zero limit,
the bound is uniform in time and the integrated error tends to zero.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory
open scoped NumberField BigOperators Classical

variable {α : Type} {l : Filter α} {T : α → Type}
  [∀ n, MeasurableSpace (T n)] [∀ n, Nonempty (T n)]

/-- Uniformity and integrability for an arbitrary family of probability
spaces, even when the parameter and its law both vary along the limit. -/
theorem integral_zero_of_all_choices (μ : ∀ n, Measure (T n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : ∀ n, T n → ℝ) (hm : ∀ᶠ n in l, Measurable (F n))
    (h : ∀ t : ∀ n, T n, Tendsto (fun n => F n (t n)) l (𝓝 0)) :
    (∀ᶠ n in l, Integrable (F n) (μ n)) ∧
      Tendsto (fun n => ∫ t, F n t ∂μ n) l (𝓝 0) := by
  have hu (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in l, ∀ t, ‖F n t‖ < δ := by
    have hp (n : α) : ∃ t, ‖F n t‖ < δ → ∀ s, ‖F n s‖ < δ := by
      by_cases hall : ∀ s, ‖F n s‖ < δ
      · exact ⟨Classical.choice (inferInstance : Nonempty (T n)), fun _ => hall⟩
      obtain ⟨t, ht⟩ := not_forall.mp hall
      exact ⟨t, fun hlt => (ht hlt).elim⟩
    choose t ht using hp
    filter_upwards [Metric.tendsto_nhds.mp (h t) δ hδ] with n hn
    exact ht n (by simpa only [dist_zero_right] using hn)
  constructor
  · filter_upwards [hm, hu 1 zero_lt_one] with n hmeas hbound
    exact (integrable_const (μ := μ n) (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun t => (hbound t).le)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hu (δ/2) (half_pos hδ)] with n hn
  rw [dist_zero_right]
  have hle := norm_integral_le_of_norm_le_const (μ := μ n) (f := F n)
    (Eventually.of_forall fun t => (hn t).le)
  exact lt_of_le_of_lt (by simpa [measureReal_def] using hle) (half_lt_self hδ)

variable {K : Type} [Field K] [NumberField K]

/-- The inner expectation in the conditional Haar law of the start. -/
def deletionAt (e : Coordinates K) (H : ℕ) {I J : Type}
    [Fintype I] (p : I → Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ (⨅ i, p i))]
    (A : J → I → ↥(cube e H) → ℂ) : ℝ :=
  𝔼 z : 𝓞 K ⧸ (⨅ i, p i),
    ⨆ j : J, ‖𝔼 i : I, 𝔼 x : ↥(cube e H),
      (((if Quotient.out z + x.val ∈ p i then (Ideal.absNorm (p i) : ℝ) else 0)
        - 1 : ℝ) : ℂ) * A j i x‖

theorem ideal_erase_time (e : Coordinates K) (μ : ∀ n, Measure (T n))
    [∀ n, IsProbabilityMeasure (μ n)]
    {I J : α → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    {P : α → ℕ} (p : ∀ n, I n → Ideal (𝓞 K)) [∀ n i, Fintype (𝓞 K ⧸ p n i)]
    [∀ n, Fintype (𝓞 K ⧸ (⨅ i, p n i))]
    (A : ∀ n, J n → I n → ↥(cube e (P n)) → T n → ℂ) {L : ℝ} (hL : 0 < L)
    (hP : Tendsto P l atTop)
    (hnorm : ∀ᶠ n in l, ∀ i, p n i ≠ ⊥ ∧
      (Ideal.absNorm (p n i) : ℝ) ≤ L * (P n : ℝ) ^ Module.finrank ℚ K)
    (hcop : ∀ᶠ n in l, Pairwise (fun i j => IsCoprime (p n i) (p n j)))
    (hA : ∀ᶠ n in l, ∀ j i x t, ‖A n j i x t‖ ≤ 1)
    (hmeas : ∀ᶠ n in l, ∀ j i x, Measurable (A n j i x))
    (hM : Tendsto (fun n => Fintype.card (I n)) l atTop)
    (hJ : Tendsto (fun n => Real.log (Fintype.card (J n)) / Fintype.card (I n)) l (𝓝 0)) :
    let F := fun n t => deletionAt e (P n) (p n) (fun j i x => A n j i x t)
    (∀ᶠ n in l, Integrable (F n) (μ n)) ∧
      Tendsto (fun n => ∫ t, F n t ∂μ n) l (𝓝 0) := by
  intro F
  refine integral_zero_of_all_choices μ F ?_ ?_
  · filter_upwards [hmeas] with n hn
    simp only [F, deletionAt, Fintype.expect_eq_sum_div_card]
    fun_prop
  · intro t
    exact ideal_erase_period e p (fun n j i x => A n j i x (t n)) hL hP hnorm hcop
      (hA.mono fun n hn j i x => hn j i x _) hM hJ

end SarnakK
