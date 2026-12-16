module

public import SarnakK.RaisingBridgeChainRealization
public import SarnakK.MarkWaveConjugate

/-!
# Quantitative bounds for a triangular presentation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

def chainSize (r s : ℕ) := 1+4*(s+1)+(s+1)^r+s

theorem law_cost_small {s r D : ℕ} (hD : 2 ≤ D) (hs : s+1 ≤ D)
    (hr : (s+1)^(r+r) ≤ D) : lawCost r s D ≤ D^4 := by
  have ht : D+1 ≤ D^2 := by nlinarith
  exact (Nat.mul_le_mul (Nat.mul_le_mul hr ht) hs).trans_eq (by ring)

namespace ChainGroup
variable {G : Type} [Group G] {r s D : ℕ} (A : ChainGroup G r s D)

theorem chart_lip (x y : Space r) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖A.chart.displacement x y‖ ≤ (lawCost r s D:ℝ)^(s+1) * ‖x-y‖ := by
  let v := A.coord.symm y
  let u := A.coord.symm x
  let R := (lawCost r s D:ℝ)
  have hr : 1 ≤ R := by unfold R; exact_mod_cast (show 1 ≤ lawCost r s D from lawCost_pos r s D)
  have hr₀ := zero_le_one.trans hr
  have hv : ‖A.coord (v⁻¹)‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hr₀).mpr
    intro i
    rw [A.inverse,show A.coord v = y from A.coord.apply_symm_apply _]
    have hc : Fintype.card (Fin r) ≤ r+r := by simp
    simpa only [R,lawCost,one_pow,mul_one] using
      polynomial_size (A.invBound i) hc le_rfl hy
  have hzero : A.coord (v*v⁻¹) = 0 := by rw [mul_inv_cancel,A.chain.zero]
  change ‖coords A.diffPoly (Sum.elim x y)‖ ≤ _
  rw [A.diff_eq,← sub_zero (A.coord _),← hzero]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖(A.coord (u*v⁻¹)-A.coord (v*v⁻¹)) i‖ ≤ _
  rw [Pi.sub_apply,A.product,A.product,show A.coord u = x from A.coord.apply_symm_apply _,
    show A.coord v = y from A.coord.apply_symm_apply _]
  have hc : Fintype.card (Fin r ⊕ Fin r) ≤ r+r := by simp
  have he := polynomial_lip (A.mulBound i) hc hr
    (pair_norm (hx.trans hr) hv) (pair_norm (hy.trans hr) hv)
  rw [pow_succ']
  exact he.trans (mul_le_mul_of_nonneg_left (pair_diff le_rfl
    (by rw [sub_self,norm_zero]; exact norm_nonneg _)) (by positivity))

theorem size (h : A.Integral) (L : ℝ) (hL : 0 ≤ L) (hL' : L ≤ D)
    (hD : 2 ≤ D) (hs : s+1 ≤ D) (hr : (s+1)^(r+r) ≤ D) :
    NilSize (A.realization L hL) (chainSize r s) (D^(chainSize r s)) := by
  have hd : 0 < D := by omega
  have hp : D ≤ D^chainSize r s := Nat.le_self_pow (by unfold chainSize; omega) _
  have hs' : s ≤ chainSize r s := Nat.le_add_left _ _
  have hm := A.model h L hL
  refine ⟨hm.exactAction,hm.sorted,hm.gen,hm.integral,?_,
    fun i => (A.mulBound i).mono hs' hp,fun i => (A.invBound i).mono hs' hp,
    hL'.trans (Nat.cast_le.mpr hp),?_⟩
  · intro (i : Fin r)
    exact (Nat.pow_le_pow_right (by omega : 0 < s+1) i.isLt.le).trans (by unfold chainSize; omega)
  intro x y hx hy
  refine (mul_le_mul hL' (A.chart_lip x y hx hy) (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have he : D*(lawCost r s D)^(s+1) ≤ D^chainSize r s := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (law_cost_small hD hs hr) _)).trans ?_
    rw [← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right hd (by unfold chainSize; omega)
  exact_mod_cast he

end ChainGroup
end SarnakK.PrimeTransfer
