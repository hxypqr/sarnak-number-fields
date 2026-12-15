module

public import SarnakK.ShortTransfer
public import SarnakK.BoxPositive

/-!
# From the iterated real limsup to eventual local bounds

Positivity controls the lower tail. The annulus count and the unit bound
on each cube ensure that the set of eventual upper bounds is nonempty.
This is needed for the real-valued limsup.
-/

@[expose] public section

namespace SarnakK
open Filter Topology
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

theorem localAverage_eventually_bounded (e : Coordinates K) (r : ℕ)
    (L : ℝ) (hL : 1 < L) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, localAverage e r L n X ≤ C := by
  obtain ⟨C, _, hC⟩ := annulus_card_bound e L hL
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with X hc hx
  intro n
  unfold localAverage
  rw [div_le_iff₀ (pow_pos hx _)]
  refine le_trans ?_ hc
  calc
    _ ≤ ∑ _x ∈ annulus K L X, (1 : ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact (le_abs_self _).trans (boxUniformity_abs_le_one (cube e n) r
        (fun i => weight .liouville (x+i)) (fun i => abs_weight_le_one _ _))
    _ = _ := by simp

/-- For fixed order and annulus the ambient threshold may depend on n. -/
theorem regularLocal_of_limsup (e : Coordinates K) (r : ℕ) (hr : 2 ≤ r)
    (L : ℝ) (hL : 1 < L)
    (h : Tendsto (fun n => limsup (localAverage e r L n) atTop) atTop (𝓝 0)) :
    RegularLocal (localAverage e r L) := by
  obtain ⟨C, hC⟩ := localAverage_eventually_bounded e r L hL
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_lt] at hn
  let S := {b : ℝ | ∀ᶠ X : ℝ in atTop, localAverage e r L n X ≤ b}
  have hmem : C ∈ S := hC.mono fun X hx => hx n
  have hinf : sInf S < ε := hn.2
  have hex : ∃ b ∈ S, b < ε := by
    by_contra! hbad
    exact hinf.not_ge (le_csInf ⟨C, hmem⟩ hbad)
  obtain ⟨b, hb, hlt⟩ := hex
  change ∀ᶠ X : ℝ in atTop, localAverage e r L n X ≤ b at hb
  filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with X hX hx
  rw [abs_of_nonneg (localAverage_nonneg e (by omega : 0 < r) L n hx)]
  exact hX.trans_lt hlt

end SarnakK
