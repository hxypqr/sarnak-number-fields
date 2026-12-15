module

public import SarnakK.BoxPositive
public import SarnakK.ShortTransfer

/-!
# An equivalent unrooted moment for the short-box input

The order of summation can be reversed before estimating the average.
The annulus need only have an upper counting estimate. No lower density
and no removal of degenerate cubes are involved.
-/

@[expose] public section

namespace SarnakK
open Filter Topology
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]

/-- Average over all cubes of an unweighted correlation on the annulus. -/
noncomputable def cubeMoment (e : Coordinates K) (s : ℕ) (L : ℝ) (h : ℕ) (X : ℝ) : ℝ :=
  (∑ p ∈ cubesIn (cube e h) s, ∑ n ∈ annulus K L X,
    ∏ ω : Finset (Fin s), weight .liouville (n + cubeVertex (cube e h) s p ω)) /
    ((cubesIn (cube e h) s).card : ℝ) / X ^ Module.finrank ℚ K

theorem cubeMoment_eq (e : Coordinates K) {s : ℕ} (hs : 0 < s) (L : ℝ) (h : ℕ) (X : ℝ) :
    cubeMoment e s L h X =
      (∑ n ∈ annulus K L X, boxUniformity (cube e h) s
        (fun i => weight .liouville (n + i)) ^ (2 ^ s : ℕ)) / X ^ Module.finrank ℚ K := by
  unfold cubeMoment
  rw [Finset.sum_comm, Finset.sum_div]
  simp only [boxUniformity_pow _ hs]

private lemma moment_bounds {ι : Type} (S : Finset ι) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1) (k : ℕ)
    {W δ C : ℝ} (hW : 0 < W) (hδ : 0 < δ) (hS : (S.card : ℝ) ≤ C * W) :
    0 ≤ (∑ i ∈ S, u i ^ (k + 1)) / W ∧
      (∑ i ∈ S, u i ^ (k + 1)) / W ≤ (∑ i ∈ S, u i) / W ∧
      (∑ i ∈ S, u i) / W ≤ C * δ + ((∑ i ∈ S, u i ^ (k + 1)) / W) / δ ^ k := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hu i) _) hW.le,
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) hW.le, ?_⟩
  · rw [pow_succ]
    exact mul_le_of_le_one_left (hu i) (pow_le_one₀ (hu i) (hu' i))
  have hx (i : ι) : u i ≤ δ + u i ^ (k + 1) / δ ^ k := by
    rcases le_total (u i) δ with h|h
    · exact h.trans (le_add_of_nonneg_right (div_nonneg (pow_nonneg (hu i) _) (by positivity)))
    · refine le_trans ?_ (le_add_of_nonneg_left hδ.le)
      rw [le_div_iff₀ (by positivity), pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h k) (hu i)
  have hlo := Finset.sum_le_sum (s := S) fun i _ => hx i
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div] at hlo
  rw [div_right_comm, div_le_iff₀ hW, add_mul,
    div_mul_cancel₀ _ hW.ne']
  linarith only [hlo, mul_le_mul_of_nonneg_right hS hδ.le]

theorem cubeMoment_bounds (e : Coordinates K) {s : ℕ} (hs : 0 < s) {L : ℝ} (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, ∀ δ : ℝ, 0 < δ →
      0 ≤ cubeMoment e s L h X ∧ cubeMoment e s L h X ≤ localAverage e s L h X ∧
      localAverage e s L h X ≤ C * δ + cubeMoment e s L h X / δ ^ (2 ^ s - 1 : ℕ) := by
  obtain ⟨C, hC, hmass⟩ := annulus_card_bound e L hL
  refine ⟨C, hC, ?_⟩
  filter_upwards [hmass, eventually_gt_atTop (0 : ℝ)] with X hcard hX
  intro h δ hδ
  let u (n : 𝓞 K) := boxUniformity (cube e h) s (fun i => weight .liouville (n + i))
  have hu (n : 𝓞 K) : 0 ≤ u n := boxUniformity_nonneg _ hs _
  have hu' (n : 𝓞 K) : u n ≤ 1 :=
    (le_abs_self _).trans (boxUniformity_abs_le_one _ _ _ fun _ => abs_weight_le_one _ _)
  have hres := moment_bounds (annulus K L X) u hu hu' (2 ^ s - 1)
    (pow_pos hX _) hδ hcard
  rw [Nat.sub_add_cancel (show 1 ≤ (2 : ℕ) ^ s from Nat.succ_le_of_lt (by positivity))] at hres
  rw [cubeMoment_eq e hs]
  exact hres

/-- The estimates for the rooted averages and for the unrooted multilinear
moments have the same strength, without uniformity in the order. -/
theorem shortBoxDecay_iff_cubeMoment (e : Coordinates K) {s : ℕ} (hs : 0 < s)
    {L : ℝ} (hL : 1 < L) :
    ShortBoxDecay (localAverage e s L) ↔ ShortBoxDecay (cubeMoment e s L) := by
  obtain ⟨C, hC, hb⟩ := cubeMoment_bounds e hs hL
  constructor
  · intro hU h X hh hX hslow
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hX.eventually hb, Metric.tendsto_nhds.mp (hU h X hh hX hslow) ε hε]
      with i hi hsmall
    obtain ⟨h₀, h₁, _⟩ := hi (h i) 1 zero_lt_one
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h₀.trans h₁)] at hsmall
    exact h₁.trans_lt hsmall
  · intro hM h X hh hX hslow
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / 2 / C
    have hδ : 0 < δ := by unfold δ; positivity
    have he : C * δ = ε / 2 := mul_div_cancel₀ _ hC.ne'
    let k : ℕ := 2 ^ s - 1
    have hsmall := Metric.tendsto_nhds.mp (hM h X hh hX hslow)
      (ε / 2 * δ ^ k) (by positivity)
    filter_upwards [hX.eventually hb, hsmall] with i hi hm
    obtain ⟨h₀, h₁, h₂⟩ := hi (h i) δ hδ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h₀.trans h₁)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀] at hm
    refine h₂.trans_lt ?_
    rw [he]
    exact (add_lt_add_right ((div_lt_iff₀ (pow_pos hδ k)).mpr hm) (ε / 2)).trans_eq
      (add_halves ε)

theorem shortBoxInput_iff_cubeMoments (e : Coordinates K) :
    ShortBoxInput e ↔ ∀ s : ℕ, 2 ≤ s → ∀ L : ℝ, 1 < L → ShortBoxDecay (cubeMoment e s L) :=
  ⟨fun hu s hs _ hL => (shortBoxDecay_iff_cubeMoment e (by omega : 0 < s) hL).mp (hu s hs _ hL),
   fun hm s hs _ hL => (shortBoxDecay_iff_cubeMoment e (by omega : 0 < s) hL).mpr (hm s hs _ hL)⟩

end SarnakK
