module

public import SarnakK.RaisingBridgePowerFlow
public import SarnakK.RaisingBridgePivot

/-!
# Logarithmic coordinates as the first coefficient of the power flow

The logarithm is triangular, with diagonal entries one. Integer powers
scale it exactly. These properties need no choice of Lie algebra basis.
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
open Polynomial

variable {x y : M.G} (u : PowerFlow M x) (v : PowerFlow M y)


def velocity (i : Fin p.dim) := (u.P i).coeff 1

theorem coeff_zero (h : NilSize M s D) (i : Fin p.dim) : (u.P i).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero,← u.coord,u.zero,h.identity,Pi.zero_apply]

theorem trivial (h : NilSize M s D) (u : PowerFlow M 1) (i : Fin p.dim) :
    u.velocity i = 0 := by
  have he : u.P i = 0 := by
    apply on_naturals
    intro n
    rw [← u.coord,u.nat,one_pow,h.identity,Pi.zero_apply,eval_zero]
  rw [velocity,he,Polynomial.coeff_zero]

theorem power_difference (h : NilSize M s D) (j : Fin p.dim)
    (he : ∀ i, i < j → M.law.coord x i = M.law.coord y i) (n : ℕ) :
    M.law.coord (x^n) j - M.law.coord (y^n) j =
      n * (M.law.coord x j - M.law.coord y j) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have hv (i) (hi : i < j) : M.law.coord (x^n) i = M.law.coord (y^n) i := by
      apply sub_eq_zero.mp
      rw [ih i (fun k hk => he _ (hk.trans hi)),he i hi,sub_self,mul_zero]
    rw [pow_succ,pow_succ,h.chain.product j hv he,ih j he,Nat.cast_succ]
    ring

theorem difference (h : NilSize M s D) (j : Fin p.dim)
    (he : ∀ i, i < j → M.law.coord x i = M.law.coord y i) :
    u.velocity j - v.velocity j = M.law.coord x j - M.law.coord y j := by
  have hp : u.P j-v.P j = X*C (M.law.coord x j - M.law.coord y j) := by
    apply on_naturals
    intro n
    rw [eval_sub,← u.coord,← v.coord,u.nat,v.nat,eval_mul,eval_X,eval_C,power_difference h j he]
  rw [velocity,velocity,← coeff_sub,hp,coeff_X_mul _ 0,coeff_C_zero]

theorem before (h : NilSize M s D) (j : Fin p.dim) :
    (∀ i, i < j → u.velocity i = v.velocity i) ↔
    (∀ i, i < j → M.law.coord x i = M.law.coord y i) := by
  constructor
  · intro he
    suffices hi : ∀ n, ∀ i : Fin p.dim, i.val = n → i < j → M.law.coord x i = M.law.coord y i from
      fun i hij => hi _ i rfl hij
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi hij
      subst n
      apply sub_eq_zero.mp
      rw [← u.difference v h i (fun k hk => ih _ hk k rfl (hk.trans hij)),he _ hij,sub_self]
  intro he i hij
  exact sub_eq_zero.mp ((u.difference v h i (fun k hk => he k (hk.trans hij))).trans
    (sub_eq_zero.mpr (he i hij)))

theorem injective (h : NilSize M s D) (he : ∀ i, u.velocity i = v.velocity i) : x = y := by
  apply M.law.coord.injective
  funext j
  have hv := (u.before v h j).mp (fun i _ => he i)
  apply sub_eq_zero.mp
  rw [← u.difference v h j hv,he,sub_self]

theorem low_zero (h : NilSize M s D) (j : Fin p.dim) :
    (∀ i, i < j → u.velocity i = 0) ↔ (∀ i, i < j → M.law.coord x i = 0) := by
  simpa only [trivial h,h.identity,Pi.zero_apply] using u.before (ofPoint h 1) h j

theorem derivative_zero (p : Polynomial ℝ) : p.derivative.eval 0 = p.coeff 1 := by
  rw [← coeff_zero_eq_eval_zero,coeff_derivative]; simp

theorem power (n : ℕ) (w : PowerFlow M (x^n)) (i : Fin p.dim) :
    w.velocity i = n * u.velocity i := by
  have he : w.P i = (u.P i).comp (C (n:ℝ)*X) := by
    apply on_naturals
    intro m
    rw [eval_comp,eval_mul,eval_C,eval_X,← Nat.cast_mul,← u.coord,← w.coord,
      u.nat,w.nat,pow_mul]
  rw [velocity,velocity,he,← derivative_zero,derivative_comp,eval_mul,eval_comp,
    derivative_C_mul,derivative_X,eval_mul,eval_C,eval_one,mul_one,eval_mul,eval_C,eval_X,
    mul_zero,derivative_zero]

theorem adjust (h : NilSize M s D) (j : Fin p.dim) (m : ℤ)
    (w : PowerFlow M (x*M.gen j^m)) (i : Fin p.dim) (hi : i ≤ j) :
    w.velocity i = u.velocity i + if i = j then (m:ℝ) else 0 := by
  have hp := h.change_axis x j m
  rw [line_int _ h.exactAction] at hp
  have hv := w.difference u h i (fun k hk => hp.1 _ (hk.trans_le hi))
  rcases lt_or_eq_of_le hi with hij|rfl
  · rw [ite_eq_right hij.ne]
    rw [hp.1 i hij] at hv
    linarith
  rw [ite_eq_left rfl]
  rw [hp.2] at hv
  linarith

end PowerFlow
end SarnakK.PrimeTransfer
