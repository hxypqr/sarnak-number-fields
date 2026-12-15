module

public import SarnakK.ShortTransfer

/-!
# Selecting a test at each exceptional centre

The supremum need not be attained. At a strict level set we can
choose a witness for each centre, without extending the choice to
centres outside that set. This also handles an empty family of tests.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

/-- At fixed complexity and fixed positive gain the selected centres
occupy a vanishing fraction of the ambient volume. -/
def SparseTests (e : Coordinates K) (tests : ℕ → Set (𝓞 K → ℂ)) : Prop :=
  ∀ k : ℕ, ∀ L : ℝ, 1 < L → ∀ (h : ℕ → ℕ) (X : ℕ → ℝ),
    Tendsto h atTop atTop → Tendsto X atTop atTop → Subpower h X →
    ∀ ρ : ℝ, 0 < ρ → ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      ∀ A : Finset (𝓞 K), A ⊆ annulus K L (X j) →
      ∀ w : ↥A → AdmissibleTests (tests k),
        (∀ n : ↥A, ρ ≤ testCorrelation e (h j) n.val (w n).val) →
        (A.card : ℝ) ≤ δ * X j ^ Module.finrank ℚ K

private theorem test_lower (e : Coordinates K) (T : Set (𝓞 K → ℂ))
    (h : ℕ) (n : 𝓞 K) : 0 ≤ maximalTest e T h n := by
  unfold maximalTest
  exact Real.iSup_nonneg fun _ => by unfold testCorrelation; positivity

theorem select_test_centres (e : Coordinates K) (T : Set (𝓞 K → ℂ))
    (h : ℕ) (B : Finset (𝓞 K)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ A : Finset (𝓞 K), A ⊆ B ∧ ∃ w : ↥A → AdmissibleTests T,
      (∀ n : ↥A, ρ ≤ testCorrelation e h n.val (w n).val) ∧
      (∑ n ∈ B, maximalTest e T h n) ≤ (B.card : ℝ) * ρ + A.card := by
  let M := maximalTest e T h
  let A := B.filter fun n => ρ < M n
  have hw (n : ↥A) : ∃ w : AdmissibleTests T, ρ ≤ testCorrelation e h n.val w.val := by
    have hm : ρ < M n.val := (Finset.mem_filter.mp n.property).2
    by_contra! hsmall
    apply hm.not_ge
    unfold M maximalTest
    exact Real.iSup_le (fun w => (hsmall w).le) hρ.le
  choose w hw' using hw
  refine ⟨A, Finset.filter_subset _ _, w, hw', ?_⟩
  calc
    _ ≤ ∑ n ∈ B, (ρ + if ρ < M n then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun n _ => ?_
      split
      · refine le_trans ?_ (le_add_of_nonneg_left hρ.le)
        unfold maximalTest
        exact Real.iSup_le (fun v => testCorrelation_le_one e h n v.val v.property.2)
          zero_le_one
      · rename_i hn
        rw [add_zero]
        exact not_lt.mp hn
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]

variable {e : Coordinates K} {tests : ℕ → Set (𝓞 K → ℂ)}

theorem maximalTestDecay_of_sparse (hs : SparseTests e tests) :
    MaximalTestDecay e tests := by
  intro k L hL h X hh hX hslow
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,hC,hcount⟩ := annulus_card_bound e L hL
  let ρ := (ε / 4) / C
  have hρ : 0 < ρ := by unfold ρ; positivity
  filter_upwards [hX.eventually hcount, hX.eventually (eventually_gt_atTop (0 : ℝ)),
    hs k L hL h X hh hX hslow ρ hρ (ε / 4) (by positivity)] with j hj hp hbound
  let B := annulus K L (X j)
  let V := X j ^ Module.finrank ℚ K
  have hV : 0 < V := by unfold V; positivity
  obtain ⟨A,ha,w,hw,hcut⟩ := select_test_centres e (tests k) (h j) B hρ
  rw [Real.dist_eq, sub_zero]
  change |(∑ n ∈ B, maximalTest e (tests k) (h j) n) / V| < ε
  have hsum : 0 ≤ ∑ n ∈ B, maximalTest e (tests k) (h j) n :=
    Finset.sum_nonneg fun n _ => test_lower e (tests k) (h j) n
  rw [abs_of_nonneg (div_nonneg hsum hV.le), div_lt_iff₀ hV]
  calc
    _ ≤ C * V * ρ + (ε / 4) * V := hcut.trans
      (add_le_add (mul_le_mul_of_nonneg_right hj hρ.le) (hbound A ha w hw))
    _ = ε / 2 * V := by unfold ρ; field_simp; ring
    _ < ε * V := mul_lt_mul_of_pos_right (half_lt_self hε) hV

theorem maximalTestDecay_iff_sparse :
    MaximalTestDecay e tests ↔ SparseTests e tests := by
  refine ⟨?_, maximalTestDecay_of_sparse⟩
  intro hdec k L hL h X hh hX hslow ρ hρ δ hδ
  have ht := hdec k L hL h X hh hX hslow
  filter_upwards [hX.eventually (eventually_gt_atTop (0 : ℝ)),
    (tendsto_order.mp ht).2 _ (mul_pos hδ hρ)] with j hp hsmall
  intro A ha w hw
  let M := maximalTest e (tests k) (h j)
  have hle (n : 𝓞 K) (hn : n ∈ A) : ρ ≤ M n := by
    refine (hw ⟨n,hn⟩).trans (le_ciSup (f := fun v : AdmissibleTests (tests k) =>
      testCorrelation e (h j) n v.val) ?_ (w ⟨n,hn⟩))
    exact ⟨1, by
      rintro _ ⟨v,rfl⟩
      exact testCorrelation_le_one _ _ _ v.val v.property.2⟩
  apply le_of_mul_le_mul_right _ hρ
  calc
    _ = ∑ _n ∈ A, ρ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ A, M n := Finset.sum_le_sum hle
    _ ≤ ∑ n ∈ annulus K L (X j), M n :=
      Finset.sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => test_lower _ _ _ _
    _ ≤ δ * ρ * X j ^ Module.finrank ℚ K := by
      unfold maximalAverage at hsmall
      exact ((div_lt_iff₀ (pow_pos hp _)).mp hsmall).le
    _ = _ := mul_right_comm _ _ _

end SarnakK
