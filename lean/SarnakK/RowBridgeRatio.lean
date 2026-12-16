module

public import SarnakK.LawEntropySlots
public import SarnakK.RowBridgeSlotBudget

/-!
# One numerical estimate for the clipped and unclipped suffix weights
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] (A : EntropySlots K) (b : A.Tuple)

def EntropySlots.rowRatio (s : A.S) : ℝ :=
  Real.exp (2 * (A.v s)⁻¹) * (1 + 4 * A.x s (b s) / Fintype.card (A.I s (b s)))

theorem EntropySlots.rowRatio_clip :
    (∏ s, (1 + 2 * A.x s (b s) / Fintype.card (A.I s (b s)))) ≤
      ∏ s, A.rowRatio b s := by
  have hx (s : A.S) := A.norm_pos s (b s)
  refine Finset.prod_le_prod₀ (fun s _ => by have := hx s; positivity) ?_
  intro s _
  unfold EntropySlots.rowRatio
  have hv := A.mass_pos s
  have h := hx s
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
    (Real.one_le_exp (by positivity : 0 ≤ 2 * (A.v s)⁻¹)))
  gcongr
  norm_num

theorem EntropySlots.sum_inverse (s : A.S) :
    (∑ i, (Fintype.card (𝓞 K ⧸ A.p s (b s) i) : ℝ)⁻¹) ≤ (A.v s)⁻¹ := by
  refine le_trans ?_ (A.small_cell s (b s))
  calc
    _ ≤ ∑ _ : A.I s (b s), (A.x s (b s))⁻¹ :=
      Finset.sum_le_sum fun i _ => inv_anti₀ (A.norm_pos s (b s)) (A.lower s (b s) i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cellMass,div_eq_mul_inv]

theorem EntropySlots.rowRatio_rest :
    restBound (fun l : Σ s, A.I s (b s) => 𝓞 K ⧸ A.p l.1 (b l.1) l.2)
      (fun s => 2 * A.x s (b s)) ≤ ∏ s, A.rowRatio b s := by
  have hs (s : A.S) : 2 ≤ (Fintype.card (A.I s (b s)) : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := A.I s (b s))
  unfold restBound
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro s _
    have hx := A.norm_pos s (b s)
    have hc : 0 < (Fintype.card (A.I s (b s)) : ℝ) - 1 := by linarith [hs s]
    positivity
  · intro s _
    have hx := A.norm_pos s (b s)
    have hc : 0 < (Fintype.card (A.I s (b s)) : ℝ) - 1 := by linarith [hs s]
    unfold EntropySlots.rowRatio
    rw [mul_div_assoc]
    refine mul_le_mul (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (A.sum_inverse b s) (by norm_num))) ?_ (by positivity)
      (Real.exp_pos _).le
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [div_le_div_iff₀ hc (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hs s) hx.le]

end SarnakK.OrdinaryLaw
