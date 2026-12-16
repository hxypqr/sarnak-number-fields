module

public import SarnakK.RaisingBridgeKernelHeight
public import SarnakK.RaisingBridgeChainSize
public import SarnakK.RaisingBridgeEnlarge

/-!
# The local Lipschitz norm of the kernel embedding and the global
growth of a generator line
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open MvPolynomial

namespace KernelChart

variable {p : Presentation} {M : Realization p} {s D r b n : ℕ}
    {w : HorizontalForm M s D} {j : Fin p.dim}
    (a : KernelChart w j r)


def lipConstant (r s : ℕ) := (Horizontal.polynomial_lip (Fin r) (s+1)).choose

theorem Bounded.lipschitz {a : KernelChart w j r} (h : a.Bounded n)
    (hc : lipConstant r s ≤ D) {x : ↥w.kernel} (hx : ‖a.coord x‖ ≤ 1) :
    ‖M.law.coord x.val‖ ≤ (D:ℝ)^(insertExponent s n+1) * ‖a.coord x‖ := by
  have hx' : a.coord x ∈ Metric.closedBall 0 1 := by simpa [Metric.mem_closedBall] using hx
  have hz : a.coord 1 ∈ Metric.closedBall 0 1 := by simp [a.chain.zero]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let P := MvPolynomial.map (algebraMap ℚ ℝ) (a.insertPoly i)
  have hd : P.totalDegree ≤ s+1 :=
    Finset.sup_le fun _ hm => (le_totalDegree (support_map_subset _ _ hm)).trans
      (a.insertPoly_degree i)
  have he (y : Space r) : eval y P = a.insert y i := by
    rw [show P = _ from rfl,eval_map,a.insertPoly_eval]
  have hb (y : Space r) (hy : y ∈ Metric.closedBall 0 1) :
      |eval y P| ≤ (D:ℝ)^insertExponent s n := by
    rw [he]
    apply h.insert_bound
    intro k
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans
      ((show ‖y‖ ≤ 1 by simpa [Metric.mem_closedBall] using hy).trans h.one)
  have hh := (Horizontal.polynomial_lip (Fin r) (s+1)).choose_spec.2 P hd 0 1 _
    one_pos (by positivity : (0:ℝ) ≤ (D:ℝ)^insertExponent s n) hb _ hx' _ hz
  rw [he,he,a.insert_coord,a.insert_coord,Subgroup.coe_one,a.size.identity,
    Pi.zero_apply,sub_zero,a.chain.zero,sub_zero,div_one] at hh
  rw [Real.norm_eq_abs,pow_succ']
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (by positivity)) (norm_nonneg _))

end KernelChart

namespace PowerPath

def globalConstant (s : ℕ) := (integer_modulus s).choose + (Horizontal.polynomial_enlarge Unit s).choose

def globalDegree (s : ℕ) := 1+(1+sampleCost s)+2*s

theorem global_bound {p : Presentation} {M : Realization p} {s D E : ℕ}
    (hM : NilSize M s D) (hd : 1 ≤ (D:ℝ)) (hd' : (s+1:ℝ)^(p.dim+p.dim) ≤ D)
    (he : D ≤ E) (hE : 2 ≤ E) (hc : globalConstant s ≤ D)
    (j : Fin p.dim) (t : ℝ) (ht : |t| ≤ (E:ℝ)+1) :
    ‖M.law.coord (line M j t)‖ ≤ (E:ℝ)^(globalDegree s) := by
  have hde : (D:ℝ) ≤ (E:ℝ) := by exact_mod_cast he
  have he' : 1 ≤ (E:ℝ) := hd.trans hde
  let B := (D:ℝ)^(sampleCost s)
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨hC,h⟩ := (integer_modulus s).choose_spec
  obtain ⟨hA,h'⟩ := (Horizontal.polynomial_enlarge Unit s).choose_spec
  have ha := (le_add_of_nonneg_left hC.le).trans (hc.trans hde)
  have hc' := (le_add_of_nonneg_right hA.le).trans (hc.trans hde)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let P := linePoly (p := p) j i
  have hdeg : P.natDegree ≤ s := (line_degree j hM.exactAction i).trans (hM.weight i)
  have hh (m : ℕ) (hm : m ≤ s) : |P.eval (m:ℝ)| ≤ B := by
    unfold P
    rw [← line_coord M, line_nat _ hM.exactAction]
    exact (gen_bound hM hd hd' j m i).trans (pow_le_pow_right₀ hd
      (Finset.le_sup (f := growth s) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))))
  have hu (y : Unit → ℝ) (hy : y ∈ Metric.closedBall 0 1) :
      |eval y (unitPoly P)| ≤ (integer_modulus s).choose * B := by
    have hy' : |y ()| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans (by simpa [Metric.mem_closedBall] using hy)
    have hy'' : y = fun _ => y () := by funext u; cases u; rfl
    rw [hy'',unitPoly_eval]
    have hz : P.eval 0 = 0 := by
      unfold P
      rw [← line_coord M,line_zero _ hM.exactAction,hM.identity,Pi.zero_apply]
    have hv := h _ hdeg B hB hh _ hy'
    rw [hz,sub_zero] at hv
    exact hv.trans (mul_le_of_le_one_right (by positivity) hy')
  have hmem : (fun _ : Unit => t) ∈ Metric.closedBall 0 ((E:ℝ)^2 * 1) := by
    rw [Metric.mem_closedBall,dist_zero_right,mul_one]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro _
    rw [Real.norm_eq_abs]
    have : 2 ≤ (E:ℝ) := by exact_mod_cast hE
    exact ht.trans (by nlinarith)
  have hb := h' _ ((unitPoly_degree P).trans hdeg) 0 1 _ one_pos (by positivity) hu
    ((E:ℝ)^2) (one_le_pow₀ he') _ hmem
  rw [unitPoly_eval] at hb
  rw [Real.norm_eq_abs,line_coord,globalDegree,pow_add (E:ℝ) _ (2*s),pow_mul,
    pow_add (E:ℝ) 1 (1+sampleCost s),pow_add (E:ℝ) 1 (sampleCost s),pow_one]
  exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul ha
    (mul_le_mul hc' (pow_le_pow_left₀ (by positivity) hde _) hB (by positivity))
    (by positivity) (by positivity)) (by positivity))

end PowerPath
end SarnakK.PrimeTransfer
