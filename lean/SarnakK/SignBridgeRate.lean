module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Quantitative choices for a growing dictionary and row bound

The cap B controls both the fluctuation and the approximation error.
A fixed multiplicative loss, such as the lattice packing constant,
can be absorbed after the sequences are fixed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology

structure RemovalRate (N J : ℕ → ℕ) (B η : ℕ → ℝ) : Prop where
  one : ∀ᶠ n in atTop, 1 ≤ B n
  many : Tendsto (fun n => (N n : ℝ) / (B n)^3) atTop atTop
  net : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, (J n : ℝ) ≤ Real.exp (d * N n / (B n)^2)
  mesh : Tendsto (fun n => B n * η n) atTop (𝓝 0)

theorem RemovalRate.threshold {N J : ℕ → ℕ} {B η : ℕ → ℝ}
    (h : RemovalRate N J B η) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (J n : ℝ) ≤ Real.exp (ε^2/8 * N n) ∧
      2 ≤ ε * (ε^2/8 * N n) ∧ B n * (4*ε+η n) ≤ δ := by
  let t := min (δ/8) 1
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [h.one,h.net (t^2/8) (by positivity),
    h.many.eventually (eventually_ge_atTop (2/(t^3/8))),
    (tendsto_order.mp h.mesh).2 _ (half_pos hδ)] with n hb hd hm hs
  have hb' := zero_lt_one.trans_le hb
  refine ⟨t/B n,div_pos ht hb',(div_le_one hb').mpr ((min_le_right _ _).trans hb),
    hd.trans_eq ?_,?_,?_⟩
  · congr 1
    ring
  · exact ((div_le_iff₀ (by positivity : 0 < t^3/8)).mp hm).trans_eq (by ring)
  · rw [mul_add,mul_left_comm (B n) 4,mul_div_cancel₀ _ hb'.ne']
    linarith only [hs,show t ≤ δ/8 from min_le_left _ _]

end SarnakK.OrdinaryLaw
