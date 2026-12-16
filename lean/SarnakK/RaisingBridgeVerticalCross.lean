module

public import SarnakK.RaisingBridgeVerticalComponent

/-!
# An invariant central line from two commuting vertical characters

If the last-axis frequency is nonzero, an earlier central line and
the last axis have a nonzero integral combination annihilating the
two characters. All real powers of this point preserve the observable.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open PowerPath MarkWave.Lifting

variable {p : Presentation} {M : Realization p} {s D r : ℕ}

open MeasureTheory AddCircle Vertical
open scoped ComplexConjugate

local notation "𝕋" => AddCircle (1:ℝ)
local notation "mC" => @haarAddCircle 1 inferInstance

namespace VerticalLine
variable {c : VerticalLine M s D} {L : ℝ} {F : Space p.dim → ℂ}

open Polynomial KernelGrowth

variable (u v : VerticalLine M s D)

def joint (a b : ℤ) (t : ℝ) := u.line.z (a*t) * v.line.z (b*t)

theorem joint_add (a b : ℤ) (t y : ℝ) :
    u.joint v a b (t+y) = u.joint v a b t * u.joint v a b y := by
  unfold joint
  rw [mul_add,mul_add,u.line.add,v.line.add]
  simp only [mul_assoc]
  rw [← mul_assoc (u.line.z ((a:ℝ)*y)),u.line.central ((a:ℝ)*y),mul_assoc]

theorem joint_nat (a b : ℤ) (n : ℕ) : u.joint v a b n = u.joint v a b 1 ^ n := by
  induction n with
  | zero => simp [joint,u.line.zero,v.line.zero]
  | succ n ih => rw [Nat.cast_succ,joint_add,ih,pow_succ]

theorem joint_flow (a b : ℤ) (w : PowerFlow M (u.joint v a b 1)) (t : ℝ) :
    w.z t = u.joint v a b t := by
  let X₁ (i) := (u.flow.P i).comp (C (a:ℝ)*X)
  let X₂ (i) := (v.flow.P i).comp (C (b:ℝ)*X)
  let R (i) := specialize (algebraMap ℚ ℝ) (M.law.mulPoly i) (Sum.elim X₁ X₂)
  have he (t : ℝ) (i) : (R i).eval t = M.law.coord (u.joint v a b t) i := by
    change _ = M.law.coord (u.flow.z (a*t)*v.flow.z (b*t)) i
    rw [M.law.mulLaw]
    unfold R
    rw [eval_specialize]
    congr 1
    funext k
    cases k <;> simp [X₁,X₂,u.flow.coord,v.flow.coord]
  have hp (i) : w.P i = R i := by
    apply on_naturals
    intro n
    rw [← w.coord,he,w.nat,u.joint_nat]
  apply M.law.coord.injective
  funext i
  rw [w.coord,hp,he]

theorem joint_integral (a b : ℤ) : u.joint v a b 1 ∈ M.lattice := by
  rw [joint,mul_one,mul_one]
  exact M.lattice.mul_mem (u.line.integral _) (v.line.integral _)

theorem joint_central (a b : ℤ) (y : M.G) : Commute (u.joint v a b 1) y := by
  show u.joint v a b 1 * y = y * u.joint v a b 1
  rw [joint,mul_assoc,v.line.central _ y,← mul_assoc,u.line.central _ y,mul_assoc]

theorem joint_active (h : u.j < v.j) {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    u.joint v a b 1 ≠ 1 := by
  intro he
  have hh := congrArg (fun x => M.law.coord x u.j) he
  dsimp only [joint] at hh
  rw [u.size.chain.add _ _ _ (.inr fun l hl => v.low l (hl.trans h) _),
    v.low u.j h,u.slope _ le_rfl,u.pivot,add_zero,mul_one,u.size.identity,Pi.zero_apply] at hh
  exact (mul_ne_zero (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr u.active)) hh

theorem joint_fixed {k l : ℤ} (hu : u.Character k F) (hv : v.Character l F)
    (x : M.G) (t : ℝ) :
    F (M.law.coord (x * u.joint v l (-k) t)) = F (M.law.coord x) := by
  rw [joint,← mul_assoc,hv,hu,← mul_assoc,fourier_coe_apply,fourier_coe_apply,
    ← Complex.exp_add]
  push_cast
  ring_nf
  simp

def jointPower (s m : ℕ) := pairExp s (1+(curveHeight s+1)+m*s)

theorem joint_size (h : Good M s D) (hc : (integer_height Unit s).choose ≤ D)
    {a b : ℤ} {m : ℕ} (ha : a.natAbs ≤ D^m) (hb : b.natAbs ≤ D^m) :
    ‖M.law.coord (u.joint v a b 1)‖ ≤ (D:ℝ)^jointPower s m := by
  obtain ⟨q⟩ := u.rational h hc
  obtain ⟨q'⟩ := v.rational h hc
  rw [joint,mul_one,mul_one]
  have hz (d : ℤ) (hd : d.natAbs ≤ D^m) : |(d:ℝ)| ≤ (D:ℝ)^m := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hd
  exact h.product (q.size_at h (hz a ha)) (q'.size_at h (hz b hb))

theorem fixed_of_pair {k l : ℤ} {m : ℕ} (h : Good M s D)
    (hc : (integer_height Unit s).choose ≤ D)
    (hj : u.j < v.j) (hl : l ≠ 0) (hk' : k.natAbs ≤ D^m) (hl' : l.natAbs ≤ D^m) :
    ∃ w : VerticalLine M s (D^jointPower s m), ∀ F : Space p.dim → ℂ,
      u.Character k F → v.Character l F → w.Fixed F := by
  let x := u.joint v l (-k) 1
  have hd : D ≤ D^jointPower s m := Nat.le_self_pow (by unfold jointPower pairExp; omega) _
  have hx : ‖M.law.coord x‖ ≤ (↑(D^jointPower s m):ℝ) := by
    rw [Nat.cast_pow]
    exact u.joint_size v h hc hl' (by simpa using hk')
  obtain ⟨w,_,hw⟩ := exists_of_point (h.size.mono le_rfl hd) x (u.joint_central v _ _)
    (u.joint_integral v _ _) hx (u.joint_active v hj hl _) (PowerFlow.ofPoint h.size x)
  refine ⟨w,?_⟩
  intro F hu hv y t
  change F (M.law.coord (y*w.flow.z t)) = _
  rw [hw,u.joint_flow v l (-k),u.joint_fixed v hu hv]

end VerticalLine
end SarnakK.PrimeTransfer
