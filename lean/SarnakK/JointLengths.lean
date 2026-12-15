module

public import SarnakK.AllLengths

/-!
# Unrestricted joint convergence

For H ≥ X the averaging in the small-box bound takes place inside a
single bounded region at scale H. This yields a pointwise estimate for
every starting point in the X-annulus. Together with the average bound
for H ≤ X it removes any relation between the two growth rates.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {s : ℕ}

/-- The large-side estimate is pointwise in the start. -/
theorem FixedSide.long_power (hs : 0 < s) (h : FixedSide e s)
    (L : ℝ) (hL : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, X ≤ (H : ℝ) → ∀ n ∈ annulus K L X,
      boxUniformity (cube e H) s (fun x => weight .liouville (n+x)) ^ (2^s : ℕ) < ε := by
  obtain ⟨Ω,hΩ,hcov⟩ := long_cover e L hL
  obtain ⟨C,hC,hlocal⟩ := localize_cube e s hs
  obtain ⟨k,hk,hreg⟩ := h.region hs Ω hΩ (show 0 < ε/2/C by positivity)
  obtain ⟨H₀,hH₀⟩ := eventually_atTop.1 (hlocal k hk (ε/2) (half_pos hε))
  obtain ⟨Y,hY⟩ := eventually_atTop.1 hreg
  filter_upwards [hcov, eventually_ge_atTop (H₀:ℝ), eventually_ge_atTop Y,
    eventually_gt_atTop (0:ℝ)] with X hslide hlarge hy hX
  intro H hH n hn
  have hpos := hX.trans_le hH
  have ht : H₀ ≤ H := by exact_mod_cast hlarge.trans hH
  let u (m : 𝓞 K) := boxUniformity (cube e k) s (fun x => weight .liouville (m+x))
  have hu (m) : 0 ≤ u m := boxUniformity_nonneg _ hs _
  have hb : (𝔼 t ∈ cube e H, u (n+t)) < ε / 2 / C := by
    refine (hslide H hH n hn u hu).trans_lt ?_
    exact (div_lt_iff₀ (pow_pos hpos _)).mpr (hY _ (hy.trans hH))
  have hm := hH₀ H ht (fun x => weight .liouville (n+x)) (fun _ => abs_weight_le_one _ _)
  have hg : C * (𝔼 t ∈ cube e H, u (n+t)) + ε / 2 < ε := by
    have h₁ := mul_lt_mul_of_pos_left hb hC
    rw [mul_div_cancel₀ _ hC.ne'] at h₁
    exact (add_lt_add_left h₁ (ε / 2)).trans_eq (add_halves ε)
  simp only [u, add_assoc] at hg
  exact hm.trans_lt hg

/-- Uniform in both variables, with no side-to-cutoff constraint. -/
theorem FixedSide.joint (hs : 0 < s) (h : FixedSide e s) (L : ℝ) (hL : 1 < L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∃ X₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → ∀ X : ℝ, X₀ ≤ X →
      |localAverage e s L H X| < ε := by
  obtain ⟨H₀,hH₀⟩ := eventually_atTop.1 (h.allLengths hs L hL ε hε)
  obtain ⟨B,hB,hcard⟩ := annulus_card_bound e L hL
  let τ := ε/2/B
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1
    ((h.long_power hs L hL (pow_pos hτ (2^s : ℕ))).and
      (hcard.and (eventually_gt_atTop (0:ℝ))))
  refine ⟨H₀,X₀,fun H hH X hX => ?_⟩
  rcases le_total (H:ℝ) X with hle | hle
  · exact hH₀ H hH X hle
  obtain ⟨hpow,hcount,hpos⟩ := hX₀ X hX
  have hb (n : 𝓞 K) (hn : n ∈ annulus K L X) :
      boxUniformity (cube e H) s (fun x => weight .liouville (n+x)) ≤ τ :=
    le_of_not_gt (fun hgt => (hpow H hle n hn).not_ge (pow_le_pow_left₀ hτ.le hgt.le _))
  rw [abs_of_nonneg (localAverage_nonneg e hs _ _ hpos.le), localAverage]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [div_le_iff₀ (pow_pos hpos _)]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcount hτ.le).trans_eq ?_
  unfold τ
  field_simp

theorem LocalUniformity.joint {α : Type} {l : Filter α} (h : LocalUniformity e)
    (hs : 2 ≤ s) {L : ℝ} (hL : 1 < L) {H : α → ℕ} {X : α → ℝ}
    (hh : Tendsto H l atTop) (hx : Tendsto X l atTop) :
    Tendsto (fun i => localAverage e s L (H i) (X i)) l (𝓝 0) := by
  have hf := (shortBoxInput_iff_fixedSide e).mp h.shortBoxInput s hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨H₀,X₀,hb⟩ := hf.joint (by omega) L hL hε
  filter_upwards [hh.eventually (eventually_ge_atTop H₀), hx.eventually (eventually_ge_atTop X₀)]
    with i hi hi'
  rw [Real.dist_eq, sub_zero]
  exact hb _ hi _ hi'

theorem joint_of_ordinary {α : Type} {l : Filter α} (h : OrdinaryChowla e)
    (hs : 2 ≤ s) {L : ℝ} (hL : 1 < L) {H : α → ℕ} {X : α → ℝ}
    (hh : Tendsto H l atTop) (hx : Tendsto X l atTop) :
    Tendsto (fun i => localAverage e s L (H i) (X i)) l (𝓝 0) :=
  (localUniformity_of_ordinaryChowla h).joint hs hL hh hx

end SarnakK
