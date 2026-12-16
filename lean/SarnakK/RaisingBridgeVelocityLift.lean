module

public import SarnakK.RaisingBridgePowerTable

/-!
# Realizing a small integral direction by a bounded lattice point

At coordinate j take an integer power to clear the denominator of the
current logarithm. Right multiplication by an integer power of generator
j adjusts that coordinate without disturbing the previous ones. Thus a
single positive multiple of the requested vector is the exact velocity.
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


namespace PowerFlow
open KernelGrowth

def correctionPower (s : ℕ) := (curveHeight s+1)+3
def liftPower (s : ℕ) := pairExp s (Table.growth s (correctionPower s)) + (curveHeight s+1+1)

theorem liftPower_pos (s : ℕ) : 0 < liftPower s := by unfold liftPower; omega

theorem correction_bound {e d b : ℕ} {z a : ℤ} (hD : 2 ≤ D)
    (hd : d ≤ D^e) (hb : b ≤ D) (hz : z.natAbs ≤ D) (ha : a.natAbs ≤ D^e) :
    ((d:ℤ)*b*z-a).natAbs ≤ D^(e+3) := by
  have hp : 0 < D := by omega
  have h₁ : ((d:ℤ)*b*z).natAbs ≤ D^(e+2) := by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hd hb) hz).trans_eq (by rw [pow_succ D (e+1),pow_succ])
  have h₂ : a.natAbs ≤ D^(e+2) := ha.trans (Nat.pow_le_pow_right hp (by omega))
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add h₁ h₂).trans ?_)
  rw [← two_mul,pow_succ' D (e+2)]
  exact Nat.mul_le_mul_right _ hD

variable {z : Fin p.dim → ℤ}

def Aligned (M : Realization p) (z : Fin p.dim → ℤ) (k B : ℕ) : Prop :=
  ∃ x ∈ M.lattice, ‖M.law.coord x‖ ≤ B ∧ ∃ (u : PowerFlow M x) (b : ℕ),
    0 < b ∧ b ≤ B ∧ ∀ i, i.val < k → u.velocity i = b * (z i:ℝ)

theorem Aligned.step (h : Good M s D) (hc : (integer_height Unit s).choose ≤ D)
    (hz : ∀ i, (z i).natAbs ≤ D) {j : Fin p.dim}
    (hx : Aligned M z j.val D) :
    Aligned M z (j.val+1) (D^liftPower s) := by
  obtain ⟨x,hi,hx,u,b,hb,hb',hv⟩ := hx
  have hd : 0 < D := le_trans (by decide) h.two
  obtain ⟨q⟩ := u.table h hc hi hx
  obtain ⟨d,hd₀,hd',a,ha,he⟩ := q.velocity j
  let t := (d:ℤ)*b*z j - a
  have ht : t.natAbs ≤ D^correctionPower s := correction_bound h.two hd' hb' (hz j) ha
  let y := x^d*M.gen j^t
  have hj : M.gen j ∈ M.lattice := by simpa using M.axis j 1
  have hy : y ∈ M.lattice := M.lattice.mul_mem (M.lattice.pow_mem hi d)
    (M.lattice.zpow_mem hj t)
  have hy' : ‖M.law.coord y‖ ≤ (↑(D^liftPower s):ℝ) := by
    obtain ⟨q'⟩ := (ofPoint h.size (M.gen j)).table h hc hj
      (by simpa using CentralDirections.generator_size h j)
    have hd'' : (d:ℤ).natAbs ≤ D^correctionPower s := by
      rw [Int.natAbs_natCast]
      exact hd'.trans (Nat.pow_le_pow_right hd (Nat.le_add_right _ _))
    have hh := q.integer h hd''
    rw [zpow_natCast] at hh
    rw [Nat.cast_pow]
    exact (h.product hh (q'.integer h ht)).trans
      (pow_le_pow_right₀ h.one (Nat.le_add_right _ _))
  have hdb : d*b ≤ D^liftPower s := by
    refine (Nat.mul_le_mul hd' hb').trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hd (Nat.le_add_left _ _)
  let w := ofPoint h.size y
  let v := ofPoint h.size (x^d)
  refine ⟨y,hy,hy',w,d*b,Nat.mul_pos hd₀ hb,hdb,?_⟩
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ hi
  rw [v.adjust h.size j t w i hij,u.power d v i,Nat.cast_mul]
  rcases lt_or_eq_of_le hij with hlt|rfl
  · rw [ite_eq_right hlt.ne,add_zero,hv i hlt,mul_assoc]
  rw [ite_eq_left rfl,he]
  unfold t
  push_cast
  ring

theorem aligned (h : Good M s D) (hc : (integer_height Unit s).choose ≤ D)
    (hz : ∀ i, (z i).natAbs ≤ D) {k : ℕ} (hk : k ≤ p.dim) :
    Aligned M z k (D^(liftPower s ^ k)) := by
  have hd : 1 ≤ D := le_trans (by decide) h.two
  induction k with
  | zero =>
    rw [pow_zero,pow_one]
    exact ⟨1,M.lattice.one_mem,by rw [h.size.identity,norm_zero]; positivity,
      ofPoint h.size _,1,Nat.one_pos,hd,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    have he : D ≤ D^(liftPower s ^ k) := Nat.le_self_pow (pow_ne_zero _ (liftPower_pos s).ne') _
    have h' : Good M s (D^(liftPower s ^ k)) :=
      ⟨h.size.mono le_rfl he,h.two.trans he,h.degree.trans he,h.card.trans he⟩
    rw [pow_succ (liftPower s) k,pow_mul]
    exact Aligned.step (j := ⟨k,hk⟩) h' (hc.trans he) (fun i => (hz i).trans he)
      (ih (Nat.le_of_succ_le hk))

theorem lattice_velocity (h : Good M s D) (hc : (integer_height Unit s).choose ≤ D)
    (hz : ∀ i, (z i).natAbs ≤ D) :
    ∃ x ∈ M.lattice, ‖M.law.coord x‖ ≤ (D:ℝ)^(liftPower s ^ p.dim) ∧
      ∃ (u : PowerFlow M x) (b : ℕ), 0 < b ∧ ∀ i, u.velocity i = b*(z i:ℝ) := by
  obtain ⟨x,hi,hx,u,b,hb,_,hv⟩ := aligned h hc hz le_rfl
  rw [Nat.cast_pow] at hx
  exact ⟨x,hi,hx,u,b,hb,fun i => hv i i.isLt⟩

end PowerFlow
end SarnakK.PrimeTransfer
