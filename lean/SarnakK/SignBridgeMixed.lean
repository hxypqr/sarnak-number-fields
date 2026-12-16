module

public import SarnakK.RaisingBridgeBlock
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# A uniform bound for the product of two auxiliary bands

Condition on one band of residues. The remaining contribution of a
single prime is centred in its own residue. Its size is controlled by
two-row packing, with no factor for the pointwise size of the frozen
band. The test word may be complex.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open PrimeTransfer
open scoped Classical BigOperators

variable {D V Y : Type} [Fintype V] [Fintype Y] {R : D → Type} [∀ i, Fintype (R i)]
    (q : ∀ i, V → R i)

def fluctuation (i : D) (z : R i) (v : V) : ℝ := rowMark q i z v - 1

omit [Fintype V] in
theorem fluctuation_centered (i : D) (v : V) : ∑ z, fluctuation q i z v = 0 := by
  simp [fluctuation,rowMark,Finset.sum_sub_distrib]

def publicBand (d : Y → D) (w : Y → ℝ) (z : ∀ j, R (d j)) (v : V) : ℝ :=
  ∑ j, w j * fluctuation q (d j) (z j) v

theorem fluctuation_pair {A C : ℝ} (hc : BlockCounts q A C)
    {i j : D} (hij : i ≠ j) (r : R i) (s : R j) :
    (∑ v, |fluctuation q i r v * fluctuation q j s v|) ≤
      (A+2*C+1) * Fintype.card V := by
  have he (k : D) (t : R k) (v : V) :
      |fluctuation q k t v| ≤ rowMark q k t v + 1 := by
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonneg (rowMark_nonneg q k t v),abs_one]
  calc
    _ ≤ ∑ v, (rowMark q i r v + 1) * (rowMark q j s v + 1) := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [abs_mul]
      exact mul_le_mul (he i r v) (he j s v) (abs_nonneg _)
        ((abs_nonneg _).trans (he i r v))
    _ ≤ _ := by
      simp only [mul_add,add_mul,mul_one,one_mul,Finset.sum_add_distrib,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,rowMark_pair,rowMark_sum]
      linarith only [hc.pair i j hij r s,hc.single i r,hc.single j s]

variable {d : Y → D} {w : Y → ℝ}

theorem fluctuation_public_bound {A C : ℝ} (hc : BlockCounts q A C)
    {i : D} (hi : ∀ j, i ≠ d j) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (r : R i) (z : ∀ j, R (d j)) :
    (∑ v, |fluctuation q i r v * publicBand q d w z v|) ≤
      (A+2*C+1) * Fintype.card V := by
  calc
    _ ≤ ∑ v, ∑ j, w j * |fluctuation q i r v * fluctuation q (d j) (z j) v| := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [publicBand,Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      rw [mul_left_comm,abs_mul,abs_of_nonneg (hw j)]
    _ ≤ ∑ j, w j * ((A+2*C+1) * Fintype.card V) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (fluctuation_pair q hc (hi j) r (z j)) (hw j)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

def frozenRow (d : Y → D) (w : Y → ℝ) (z : ∀ j, R (d j))
    (i : D) (a : ℝ) (f : V → ℂ) (r : R i) : ℂ :=
  (a : ℂ) * 𝔼 v, ((fluctuation q i r v * publicBand q d w z v : ℝ) : ℂ) * f v

theorem frozenRow_centered (z : ∀ j, R (d j)) (i : D) (a : ℝ) (f : V → ℂ) :
    ∑ r, frozenRow q d w z i a f r = 0 := by
  unfold frozenRow
  rw [← Finset.mul_sum,← Finset.expect_sum_comm]
  simp only [← Finset.sum_mul,← Complex.ofReal_sum,fluctuation_centered,
    zero_mul,Complex.ofReal_zero,Finset.expect_const_zero,mul_zero]

theorem frozenRow_sub (z : ∀ j, R (d j)) (i : D) (a : ℝ) (f g : V → ℂ) (r : R i) :
    frozenRow q d w z i a (f-g) r =
      frozenRow q d w z i a f r - frozenRow q d w z i a g r := by
  simp only [frozenRow,Pi.sub_apply,mul_sub,Finset.expect_sub_distrib]

theorem frozenRow_bound [Nonempty V] {A C : ℝ} (hc : BlockCounts q A C)
    {i : D} (hi : ∀ j, i ≠ d j) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (z : ∀ j, R (d j)) {a κ L : ℝ} (ha : |a| ≤ κ) (hL : 0 ≤ L)
    (f : V → ℂ) (hf : ∀ v, ‖f v‖ ≤ L) (r : R i) :
    ‖frozenRow q d w z i a f r‖ ≤ (κ*(A+2*C+1)) * L := by
  rw [frozenRow,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc κ]
  refine mul_le_mul ha ?_ (norm_nonneg _) ((abs_nonneg _).trans ha)
  rw [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ v, |fluctuation q i r v * publicBand q d w z v| * L := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf v) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,mul_right_comm _ L]
      exact mul_le_mul_of_nonneg_right (fluctuation_public_bound q hc hi hw hs r z) hL

theorem frozenRow_average {I : Type} [Fintype I] [Nonempty I]
    (t : I → D) (u : I → ℝ) (r : ∀ i, R (t i))
    (z : ∀ j, R (d j)) (f : V → ℂ) :
    (𝔼 i, frozenRow q d w z (t i) (Fintype.card I * u i) f (r i)) =
      𝔼 v, ((publicBand q t u r v * publicBand q d w z v : ℝ) : ℂ) * f v := by
  simp only [frozenRow,Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun v _ => ?_
  rw [Fintype.expect_eq_sum_div_card,div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  simp only [publicBand,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end SarnakK.OrdinaryLaw
