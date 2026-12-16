module

public import SarnakK.RaisingBridgeVelocityLift
public import SarnakK.RaisingBridgeSmallKernel
public import SarnakK.RaisingBridgeVerticalFamily

/-!
# Removing the final coordinate from the centrality equations

The final basis vector is always central. A second direction therefore
yields a small integral null vector with nonempty support strictly
before the last coordinate.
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

namespace CentralDirections
open MvPolynomial Horizontal KernelGrowth


theorem last_velocity (h : NilSize M s D) {j : Fin p.dim} (hj : ∀ i, i ≤ j)
    (u : PowerFlow M (M.gen j)) (i : Fin p.dim) :
    u.velocity i = if i = j then 1 else 0 := by
  have hz (l) (hl : l < j) : M.law.coord (M.gen j) l = 0 := by
    rw [h.gen,Pi.single_eq_of_ne hl.ne]
  rcases lt_or_eq_of_le (hj i) with hi|rfl
  · rw [ite_eq_right hi.ne]
    exact (u.low_zero h j).mpr hz _ hi
  have he := u.difference (PowerFlow.ofPoint h 1) h i (fun l hl => by
    rw [hz _ hl,h.identity,Pi.zero_apply])
  rw [PowerFlow.trivial h,h.gen,Pi.single_eq_same,h.identity,Pi.zero_apply,sub_zero,sub_zero] at he
  rw [ite_eq_left rfl]
  exact he

def System (M : Realization p) {κ : Type} (A : κ → Fin p.dim → ℤ) : Prop :=
  ∀ {x : M.G} (u : PowerFlow M x),
    (∀ y, Commute x y) ↔ ∀ k, ∑ i, (A k i:ℝ) * u.velocity i = 0

variable {κ : Type} {A : κ → Fin p.dim → ℤ} {j : Fin p.dim}

theorem System.last (hA : System M A) (h : NilSize M s D) (hj : ∀ i, i ≤ j) (k : κ) :
    A k j = 0 := by
  have he : M.gen j = M.law.axis j 1 := M.law.coord.injective (by rw [h.gen,M.law.coord_axis])
  have hc (y) : Commute (M.gen j) y := by
    rw [he]
    exact GradedGroup.axis_comm h.identity (fun i => h.sorted (hj i)) _ _
  have hh := (hA (PowerFlow.ofPoint h (M.gen j))).mp hc k
  simp only [last_velocity h hj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Int.cast_eq_zero] at hh
  exact hh

theorem System.real_vector (hA : System M A) (h : NilSize M s D) (hj : ∀ i, i ≤ j)
    (hn : ¬SingleCenter M j) :
    ∃ x : Space p.dim, (∀ k, ∑ i ∈ Finset.univ.erase j, (A k i:ℝ)*x i = 0) ∧
      ∃ i ∈ Finset.univ.erase j, x i ≠ 0 := by
  unfold SingleCenter at hn
  push Not at hn
  obtain ⟨y,hy,i,hi,hne⟩ := hn
  let u := PowerFlow.ofPoint h y
  refine ⟨u.velocity,?_,?_⟩
  · intro k
    have he := (hA u).mp hy k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),hA.last h hj,Int.cast_zero,
      zero_mul,zero_add] at he
    exact he
  by_contra! hz
  exact hne ((u.low_zero h j).mp (fun l hl => hz l
    (Finset.mem_erase.mpr ⟨hl.ne,Finset.mem_univ _⟩)) i hi)

theorem System.small_vector {B : ℕ} (hA : System M A) (h : NilSize M s D)
    (hj : ∀ i, i ≤ j) (hn : ¬ SingleCenter M j)
    (hb : 2 ≤ B) (hd : p.dim ≤ B) (ha : ∀ k i, (A k i).natAbs ≤ B) :
    ∃ z : Fin p.dim → ℤ, (∀ i, (z i).natAbs ≤ B^SmallKernel.exponent p.dim) ∧
      (∃ i, i < j ∧ z i ≠ 0) ∧ ∀ k, ∑ i, A k i*z i = 0 := by
  obtain ⟨x,hx,hx'⟩ := hA.real_vector h hj hn
  have hcard : (Finset.univ.erase j).card ≤ p.dim := by
    exact Finset.card_erase_le.trans (by simp)
  obtain ⟨z,hz,⟨i,hi,hne⟩,he⟩ := SmallKernel.exists_on A x hb (hcard.trans hd) hcard ha hx hx'
  have hij := (Finset.mem_erase.mp hi).1
  refine ⟨z,hz,⟨i,lt_of_le_of_ne (hj i) hij,hne⟩,?_⟩
  intro k
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),hA.last h hj,zero_mul,zero_add,he]

theorem System.lift {B : ℕ} (hA : System M A) (h : Good M s B)
    (hc : (integer_height Unit s).choose ≤ B) {z : Fin p.dim → ℤ}
    (hz : ∀ i, (z i).natAbs ≤ B) (hn : ∃ i, i < j ∧ z i ≠ 0)
    (he : ∀ k, ∑ i, A k i*z i = 0) :
    ∃ x : M.G, (∀ y, Commute x y) ∧ x ∈ M.lattice ∧
      ‖M.law.coord x‖ ≤ (B:ℝ)^(PowerFlow.liftPower s ^ p.dim) ∧
      ∃ i, i < j ∧ M.law.coord x i ≠ 0 := by
  obtain ⟨x,hi,hx,u,b,hb,hv⟩ := PowerFlow.lattice_velocity h hc hz
  refine ⟨x,(hA u).mpr ?_,hi,hx,?_⟩
  · intro k
    have hzero : (∑ i, (A k i:ℝ)*(z i:ℝ)) = 0 := by exact_mod_cast he k
    calc
      _ = b * (∑ i, (A k i:ℝ)*(z i:ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hv,mul_left_comm]
      _ = 0 := by rw [hzero,mul_zero]
  obtain ⟨i,hij,hne⟩ := hn
  by_contra! h0
  have he' := (u.low_zero h.size j).mpr h0 _ hij
  rw [hv] at he'
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') (Int.cast_ne_zero.mpr hne) he'

end CentralDirections
end SarnakK.PrimeTransfer
