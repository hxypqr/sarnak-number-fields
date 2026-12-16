module

public import SarnakK.CompactNet

/-!
# Power-scale names on a bounded finite-dimensional ball
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open Hecke Filter Metric

/-- No continuity of the choice map is required. All names are points of
the same closed unit ball, even when the input lies outside it. -/
def UnitNames (E : Type) [NormedAddCommGroup E] (D a b : ℕ) : Prop :=
  ∃ t : Finset E, t.card ≤ D^b ∧ (∀ x ∈ t, ‖x‖ ≤ 1) ∧
    ∃ q : E → ↥t, ∀ x : E, ‖x‖ ≤ 1 → ‖x-(q x).val‖ ≤ ((D:ℝ)^a)⁻¹

theorem unit_names (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℕ) :
    ∃ b : ℕ, ∀ᶠ D : ℕ in atTop, UnitNames E D a b := by
  obtain ⟨C,_,h⟩ := compact_net (isCompact_closedBall (0:E) 1)
  refine ⟨a*Module.finrank ℝ E+1,?_⟩
  filter_upwards [eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop C)] with D hd hc
  have hd' : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  have hp := zero_lt_one.trans_le hd'
  obtain ⟨t,ht,hc',hcov⟩ := h ((D:ℝ)^a)⁻¹ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hd'))
  have hcard : t.card ≤ D^(a*Module.finrank ℝ E+1) := by
    rw [inv_inv] at hc'
    have hv := hc'.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [← pow_mul,← pow_succ'] at hv
    exact_mod_cast hv
  have h₀ : ∃ y ∈ t, dist (0:E) y ≤ ((D:ℝ)^a)⁻¹ :=
    hcov _ (by simp)
  have pick (x : E) : ∃ y : ↥t, ‖x‖ ≤ 1 → ‖x-y.val‖ ≤ ((D:ℝ)^a)⁻¹ := by
    by_cases hx : ‖x‖ ≤ 1
    · obtain ⟨y,hy,hxy⟩ := hcov x (by simpa only [mem_closedBall,dist_zero_right] using hx)
      exact ⟨⟨y,hy⟩,fun _ => by simpa only [dist_eq_norm] using hxy⟩
    exact ⟨⟨_,h₀.choose_spec.1⟩,fun he => (hx he).elim⟩
  choose q hq using pick
  refine ⟨t,hcard,?_,q,hq⟩
  intro x hx
  simpa only [mem_closedBall,dist_zero_right] using ht (show x ∈ (↑t : Set E) from hx)

end SarnakK.PrimeTransfer.MarkGraph
