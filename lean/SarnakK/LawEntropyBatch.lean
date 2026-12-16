module

public import SarnakK.RowBridgeRatio
public import SarnakK.LawEntropyChoice

/-!
# A common penalty for entropy and row concentration

The product of the individual row ratios controls both the entropy
information penalty and the square root of the new weight bound.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] (X : EntropySlots K) (b : X.Tuple)

def EntropySlots.spanSize : ℝ := ∏ s, X.x s (b s)

def EntropySlots.penalty : ℝ := ∏ s, X.rowRatio b s

theorem EntropySlots.spanSize_pos : 0 < X.spanSize b :=
  Finset.prod_pos fun s _ => X.norm_pos s (b s)

theorem EntropySlots.penalty_one : 1 ≤ X.penalty b := by
  refine Finset.one_le_prod₀ ?_
  intro s _
  have hv := X.mass_pos s
  have hx := X.norm_pos s (b s)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
    (le_add_of_nonneg_right (by positivity))

theorem EntropySlots.count_le_span (hs : ∑ s, (X.v s)⁻¹ ≤ 1/12) :
    (∏ s, (Fintype.card (X.I s (b s)) : ℝ)) ≤ X.spanSize b := by
  refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
  intro s _
  have hv : (X.v s)⁻¹ ≤ 1 :=
    (Finset.single_le_sum (f := fun t => (X.v t)⁻¹)
      (fun t _ => (inv_pos.mpr (X.mass_pos t)).le) (Finset.mem_univ s)).trans
      (hs.trans (by norm_num))
  exact (div_le_one (X.norm_pos s (b s))).mp ((X.small_cell s (b s)).trans hv)

private theorem ratio_square {x m u v : ℝ} (hx : 0 ≤ x) (hm : 2 ≤ m)
    (hv : 0 ≤ v) (hu : u ≤ v) :
    Real.exp (2*u) * (2*x)^2 / (m-1) * 2 / m ≤
      (Real.exp (2*v) * (1 + 4*x/m))^2 := by
  have hm' : 0 < m-1 := by linarith
  have hm'' : 0 < m := by linarith
  have he : Real.exp (2*u) ≤ Real.exp (2*v)^2 := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith
  calc
    _ = Real.exp (2*u) * ((2*x)^2 / (m-1) * 2 / m) := by ring
    _ ≤ Real.exp (2*v)^2 * (4*x/m)^2 := by
      refine mul_le_mul he ?_ (by positivity) (sq_nonneg _)
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg x)]
    _ ≤ _ := by
      rw [mul_pow]
      gcongr
      exact le_add_of_nonneg_left zero_le_one

theorem EntropySlots.weightCap_le :
    (∏ s, weightCap (chosenIdeals X.ideals b) (fun t => 2 * X.x t (b t)) s) ≤
      X.penalty b ^ 2 := by
  have hc (s : X.S) : 2 ≤ (Fintype.card (X.I s (b s)) : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := X.I s (b s))
  rw [EntropySlots.penalty,← Finset.prod_pow]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro s _
    have h : 0 < (Fintype.card (X.I s (b s)) : ℝ) - 1 := by linarith [hc s]
    unfold weightCap
    positivity
  · intro s _
    exact ratio_square (X.norm_pos s (b s)).le (hc s)
      (inv_pos.mpr (X.mass_pos s)).le (X.sum_inverse b s)

end SarnakK.OrdinaryLaw
