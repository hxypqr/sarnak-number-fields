module

public import SarnakK.RaisingBridgeVerticalBounds
public import SarnakK.RaisingBridgeChainSample

/-!
# An integral realization of the central quotient with a uniform height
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


namespace VerticalChart
variable {c : VerticalLine M s D} (a : VerticalChart c r)


variable {a} {q : c.RationalCurve} {n : ℕ}

structure Ready (r s D : ℕ) : Prop where
  two : 2 ≤ D
  degree : s+1 ≤ D
  card : (s+1)^((r+1)+(r+1)) ≤ D
  interpolation : (integer_height Unit s).choose ≤ D
  newDegree : VerticalChart.degree s + 1 ≤ D
  newCard : (VerticalChart.degree s + 1)^(r+r) ≤ D
  grid : ChainLaw.gridFactor r (VerticalChart.degree s) ≤ D

theorem ready (r s : ℕ) : ∀ᶠ D : ℕ in Filter.atTop, Ready r s D := by
  open Filter in
    filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (s+1),
      eventually_ge_atTop ((s+1)^((r+1)+(r+1))),
      eventually_ge_atTop (integer_height Unit s).choose,
      eventually_ge_atTop (degree s + 1),eventually_ge_atTop ((degree s + 1)^(r+r)),
      eventually_ge_atTop (ChainLaw.gridFactor r (degree s))] with
      D hd hs hc hi hd' hc' hgrid
  exact ⟨hd,hs,hc,hi,hd',hc',hgrid⟩

def cost (s n : ℕ) := valueExp s n + 1 + (n+1)

namespace Bounded
variable (h : a.Bounded q n) (ht : Ready r s D)

theorem closed (h : a.Bounded q n) : ChainLaw.Closed a.coord :=
  fun _ _ => a.mul_integral h.clear

theorem fits (ht : Ready r s D) (n : ℕ) :
    ChainLaw.gridFactor r (degree s) * D^valueExp s n ≤ D^cost s n := by
  have hd : 0 < D := le_trans (by decide) ht.two
  refine (Nat.mul_le_mul_right _ ht.grid).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hd (Nat.le_add_right _ _)

include h ht in
theorem mul_size (i) : PolySize (degree s) (D^cost s n) (a.mulPoly q i) := by
  have hd : (degree s:ℝ) ≤ D := by exact_mod_cast (Nat.le_succ _).trans ht.newDegree
  refine h.closed.mul_height ?_ (one_le_pow₀ (le_trans (by decide : 1 ≤ 2) ht.two))
    (fits ht n) i _ (a.mul_degree q i) (fun x y => a.product q x y i)
  intro x y hx hy k
  rw [Nat.cast_pow]
  exact h.mul (hx.trans hd) (hy.trans hd) k

include h ht in
theorem inv_size (i) : PolySize (degree s) (D^cost s n) (a.invPoly q i) := by
  have hd : (degree s:ℝ) ≤ D := by exact_mod_cast (Nat.le_succ _).trans ht.newDegree
  refine h.closed.inv_height a.chain ?_ (one_le_pow₀ (le_trans (by decide : 1 ≤ 2) ht.two))
    (fits ht n) i _ (a.inv_degree q i) (fun x => a.inverse q x i)
  intro x hx k
  rw [Nat.cast_pow]
  exact h.inv (hx.trans hd) k

def group (h : a.Bounded q n) (ht : Ready r s D) : ChainGroup c.Q r (degree s) (D^cost s n) where
  coord := a.coord
  chain := a.chain
  positive := by unfold degree kernelOrder; positivity
  mul := a.mulPoly q
  inv := a.invPoly q
  mulBound := h.mul_size ht
  invBound := h.inv_size ht
  product := a.product q
  inverse := a.inverse q

theorem integral : (h.group ht).Integral :=
  (h.group ht).integral_of_mul h.closed

theorem size : NilSize ((h.group ht).realization ((D:ℝ)^(n+1)) (by positivity))
    (chainSize r (degree s)) ((D^cost s n)^chainSize r (degree s)) := by
  have hd : 0 < D := le_trans (by decide) ht.two
  have he : D ≤ D^cost s n := Nat.le_self_pow (by unfold cost; omega) _
  have hl : (D:ℝ)^(n+1) ≤ (↑(D^cost s n):ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right hd (Nat.le_add_left (n+1) (valueExp s n+1))
  exact (h.group ht).size (h.integral ht) _ _ hl (ht.two.trans he)
    (ht.newDegree.trans he) (ht.newCard.trans he)

end Bounded
end VerticalChart
end SarnakK.PrimeTransfer
