module

public import SarnakK.RaisingBridgeKernelConjugate
public import SarnakK.RaisingBridgeNormalize

/-!
# A quantitative integral model of the kernel of a horizontal form

The model uses an integral sublattice of the ambient lattice. Its
projection is linear, while the inverse chart is polynomial. The
dimension, degree and height bounds hold uniformly over all ambient
presentations of the permitted size.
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

open PowerPath

def order (r s n : ℕ) := 1 + (loss s n + (opExponent s n + 1)) * chainSize r (kernelOrder s)

structure Ready (r s D : ℕ) : Prop where
  two : 2 ≤ D
  degree : s+1 ≤ D
  card : (s+1)^((r+1)+(r+1)) ≤ D
  height : heightThreshold r s ≤ D
  newDegree : kernelOrder s+1 ≤ D
  newCard : (kernelOrder s+1)^(r+r) ≤ D
  lip : lipConstant r s ≤ D
  growth : globalConstant s ≤ D

variable {a} {E : ℕ}

set_option maxHeartbeats 800000 in
theorem Bounded.model (h : a.Bounded n) (ha : a.Clear b) (ht : Ready r s D) (he : D ≤ E)
    (hlip : ∀ t : ℝ, |t| ≤ 1 → p.L * ‖M.law.coord (line M j t)‖ ≤ E * |t|) :
    Nonempty (KernelModel (w.normalized j a.pivot.active a.size hlip) r
      (order r s n) (E^order r s n)) := by
  let z := loss s n + (opExponent s n + 1)
  let T := E^z
  have hz : 0 < z := by unfold z; omega
  have hE : 0 < E := h.pos.trans he
  have he' : E ≤ T := Nat.le_self_pow hz.ne' E
  have hd : D ≤ T := he.trans he'
  have ht' : D^(opExponent s n + 1) ≤ T :=
    (Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right hE (Nat.le_add_left _ _))
  let A : ChainGroup ↥w.kernel r (kernelOrder s) T :=
    a.group (fun i => (h.mul_height ha ht.height i).mono le_rfl ht')
      (fun i => (h.inv_height ha ht.height i).mono le_rfl ht')
  have hi : A.Integral := A.integral_of_mul fun _ _ => a.mul_integral ha
  let L := (E:ℝ)^loss s n
  have hL : 0 ≤ L := by unfold L; positivity
  have hL' : L ≤ T := by
    unfold L T
    exact_mod_cast Nat.pow_le_pow_right hE (Nat.le_add_right (loss s n) (opExponent s n + 1))
  have hb := A.size hi L hL hL' (ht.two.trans hd) (ht.newDegree.trans hd) (ht.newCard.trans hd)
  have hs : chainSize r (kernelOrder s) ≤ order r s n :=
    (Nat.le_mul_of_pos_left _ hz).trans (Nat.le_add_left _ _)
  have hc : T^chainSize r (kernelOrder s) ≤ E^order r s n := by
    unfold T
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hE (Nat.le_add_left _ _)
  refine ⟨A.presentation L hL,A.realization L hL,le_rfl,hb.mono hs hc,
    w.kernel.subtype,?_,fun x => a.realize (a.read x),?_,
    fun i => (C (a.scale:ℝ)⁻¹ * X (a.indices.keep i)),?_,?_,?_⟩
  · intro γ hγ
    exact a.ambient_integral ha (A.closure_integral hi hγ)
  · intro x hx
    change (w.coefficient j:ℝ)⁻¹ * w.value x = 0 at hx
    have hn : (w.coefficient j:ℝ) ≠ 0 := by exact_mod_cast a.pivot.active
    have hm := (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hn)
    exact congrArg Subtype.val (a.realize_read (⟨x,hm⟩ : ↥w.kernel))
  · intro i
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,totalDegree_X,zero_add]
    exact Nat.le_add_right _ _
  · intro x i
    change a.read (a.realize (a.read x)).val i = _
    rw [a.read_realize,map_mul,eval_C,eval_X,inv_mul_eq_div]
    rfl
  exact h.distortion ht.two ht.degree he ht.lip ht.growth

end KernelChart

namespace HorizontalForm.Pivot

open PowerPath KernelChart

variable {p : Presentation} {M : Realization p} {s D r E : ℕ}
    {w : HorizontalForm M s D} {j : Fin p.dim}

def modelOrder (r s : ℕ) := KernelChart.order r s (denExponent (r+1) s + 4)

theorem model (hj : w.Pivot j) (h : NilSize M s D) (hr : p.dim = r+1)
    (ht : KernelChart.Ready r s D) (he : D ≤ E)
    (hlip : ∀ t : ℝ, |t| ≤ 1 → p.L * ‖M.law.coord (line M j t)‖ ≤ E * |t|) :
    Nonempty (KernelModel (w.normalized j hj.active h hlip) r
      (modelOrder r s) (E^modelOrder r s)) := by
  have hc : (s+1)^(p.dim+p.dim) ≤ D := by rw [hr]; exact ht.card
  have h' : (hj.chart h hr).Bounded (denExponent (r+1) s + 4) :=
    ⟨le_trans (by decide) ht.two,hc,
      hj.bound h hr ((Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)).trans hc)⟩
  exact h'.model (hj.clear h hr) ht he hlip

end HorizontalForm.Pivot
end SarnakK.PrimeTransfer
