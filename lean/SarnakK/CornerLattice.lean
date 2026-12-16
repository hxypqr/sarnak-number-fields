module

public import SarnakK.CornerShifts
public import SarnakK.RaisingBridgeNilSize

/-!
# Ordered integer shifts exhaust the lattice
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open Finset NumberField DifferenceLaw
open scoped Classical BigOperators

open PrimeTransfer
variable {p : Presentation} {M : Realization p}

theorem prefix_product (h : M.Exact) (z : Fin p.dim → ℤ) (k : ℕ) :
    ∃ a ∈ M.lattice, ∀ x : M.G,
      prefixAction p.chart (M.law.coord x) z k = M.law.coord (x*a) := by
  induction k with
  | zero => exact ⟨1,M.lattice.one_mem,fun x => by rw [mul_one]; rfl⟩
  | succ k ih =>
    obtain ⟨a,ha,he⟩ := ih
    by_cases hk : k < p.dim
    · let i : Fin p.dim := ⟨k,hk⟩
      refine ⟨a * M.gen i ^ z i,M.lattice.mul_mem ha (M.axis i (z i)),?_⟩
      intro x
      rw [prefixAction,dite_eq_left hk,he,← mul_assoc,h.power]
    exact ⟨a,ha,fun x => by rw [prefixAction,dite_eq_right hk,he]⟩

theorem prefix_integral (h : IntegralModel M) (z : Fin p.dim → ℤ) (k : ℕ) (i : Fin p.dim) :
    ∃ n : ℤ, prefixAction p.chart 0 z k i = n := by
  obtain ⟨a,ha,he⟩ := prefix_product h.exactAction z k
  have ht := he 1
  rw [h.exactAction.zero,one_mul] at ht
  rw [ht]
  exact (h.integral a).mp ha i

theorem action_surjective (h : IntegralModel M) {a : M.G} (ha : a ∈ M.lattice) :
    ∃ z, ∀ x : M.G, latticeAction p.chart (M.law.coord x) z = M.law.coord (x*a) := by
  have aux (k : ℕ) (hk : k ≤ p.dim) : ∃ z, ∀ i : Fin p.dim, i.val < k →
      prefixAction p.chart 0 z k i = M.law.coord a i := by
    induction k with
    | zero => exact ⟨0, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨z,hz⟩ := ih (by omega)
      let j : Fin p.dim := ⟨k,hk⟩
      obtain ⟨u,hu⟩ := (h.integral a).mp ha j
      obtain ⟨v,hv⟩ := prefix_integral h z k j
      let w := Function.update z j (u-v)
      have he : prefixAction p.chart 0 w k = prefixAction p.chart 0 z k := by
        apply prefixAction_eq
        intro i hi
        exact Function.update_of_ne (ne_of_lt (show i < j from hi)) _ _
      refine ⟨w,?_⟩
      intro i hi
      rw [prefixAction,dite_eq_left (show k < p.dim from hk),he]
      change p.chart.shift j (prefixAction p.chart 0 z k) (w j) i = _
      unfold Chart.shift
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|hij
      · rw [p.chart.earlier j i hlt]
        exact hz i hlt
      rw [show i = j from Fin.ext hij,p.chart.diagonal,hu,hv,
        show w j = u-v from Function.update_self ..,Int.cast_sub]
      ring
  obtain ⟨z,hz⟩ := aux p.dim le_rfl
  obtain ⟨b,_,he⟩ := prefix_product h.exactAction z p.dim
  have hb := he 1
  rw [one_mul,h.exactAction.zero] at hb
  have hba : b = a := M.law.coord.injective (hb.symm.trans (funext fun i => hz i i.isLt))
  subst b
  exact ⟨z,he⟩

theorem lattice_quotient (h : IntegralModel M) (u v : Fin p.dim → ℤ) :
    ∃ z : Fin p.dim → ℤ, ∀ x y,
      p.chart.displacement (latticeAction p.chart x u) (latticeAction p.chart y v) =
        p.chart.displacement (latticeAction p.chart x z) y := by
  obtain ⟨a,ha,hA⟩ := prefix_product h.exactAction u p.dim
  obtain ⟨b,hb,hB⟩ := prefix_product h.exactAction v p.dim
  obtain ⟨z,hz⟩ := action_surjective h (M.lattice.mul_mem ha (M.lattice.inv_mem hb))
  refine ⟨z,?_⟩
  intro X Y
  obtain ⟨x,rfl⟩ := M.law.coord.surjective X
  obtain ⟨y,rfl⟩ := M.law.coord.surjective Y
  rw [hz]
  unfold latticeAction
  rw [hA,hB,h.exactAction.diff,h.exactAction.diff,mul_inv_rev]
  simp only [mul_assoc]

end SarnakK.Malcev
