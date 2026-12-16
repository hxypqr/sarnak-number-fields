module

public import SarnakK.RaisingBridgeVerticalRational

/-!
# A polynomially bounded sublattice in the quotient by a central line

The omitted coordinate in the product of two representatives is
a pure mixed term. Its extra divisibility covers both the leading
coordinate of the line and the denominators of its parametrization.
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


namespace IntegerMultiple
open MvPolynomial

variable {ι : Type} {b m : ℕ}

theorem rational_difference (p : MvPolynomial ι ℚ)
    (hb : ∀ a ∈ p.support, (p.coeff a).den ∣ b) {x : ι → ℝ} (hx : ∀ i, IntegerMultiple (b*m) (x i)) :
    IntegerMultiple m (p.eval₂ (algebraMap ℚ ℝ) x - p.eval₂ (algebraMap ℚ ℝ) 0) := by
  rw [eval₂_eq,eval₂_eq,← Finset.sum_sub_distrib]
  apply sum
  intro a ha'
  by_cases ha : a.support.Nonempty
  · obtain ⟨i,hi⟩ := ha
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle : 1 ≤ ∑ j ∈ a.support, a j :=
      hpos.trans_le (Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi)
    have hm := (prod (k := fun j => a j) a.support (fun j _ => hx j)).weaken
      (dvd_pow_self _ (by omega))
    rw [Finset.prod_eq_zero (f := fun j => (0 : ι → ℝ) j ^ a j) hi,mul_zero,sub_zero]
    · exact rational (hb _ ha') hm
    rw [Pi.zero_apply,zero_pow hpos.ne']
  rw [Finset.not_nonempty_iff_eq_empty.mp ha,Finset.prod_empty,Finset.prod_empty,sub_self]
  exact zero _


end IntegerMultiple

namespace VerticalLine.RationalCurve

variable {c : VerticalLine M s D} (q : RationalCurve c)

theorem multiple {m : ℕ} {t : ℝ} (ht : IntegerMultiple (q.denominator*m) t) (i : Fin p.dim) :
    IntegerMultiple m (M.law.coord (c.line.z t) i) := by
  have h := IntegerMultiple.rational_difference (q.P i) (q.dvd i) (x := fun _ => t)
    (fun _ => ht)
  have hz : (q.P i).eval₂ (algebraMap ℚ ℝ) 0 = 0 := by
    simpa only [Pi.zero_def,c.line.zero,c.size.identity,Pi.zero_apply] using (q.eval 0 i).symm
  rw [hz,sub_zero,← q.eval] at h
  exact h

def chart (hr : p.dim = r+1) : VerticalChart c r where
  indices := OmitAxis.of_dim (j := c.j) c.j hr
  scale := mulDen M * q.denominator * c.a.natAbs
  pos := Nat.mul_pos (Nat.mul_pos (mulDen_pos _) q.pos) (Int.natAbs_pos.mpr c.active)

def scaleDegree (r s : ℕ) := denExponent (r+1) s + denDegree (r+1) s + 1

theorem chart_bound (hd : 0 < D) (hr : p.dim = r+1) :
    (q.chart hr).scale ≤ D^scaleDegree r s := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (mulDen_bound c.size hd) (q.bound hd)) c.height
  rw [hr] at hh
  rw [scaleDegree,pow_succ,pow_add]
  exact hh

end VerticalLine.RationalCurve

namespace VerticalChart

variable {c : VerticalLine M s D} (a : VerticalChart c r)

def Clear (q : c.RationalCurve) := a.scale = mulDen M * q.denominator * c.a.natAbs

def IntegralPoint (x : c.Q) := ∀ i, ∃ z : ℤ, a.coord x i = z

theorem rep_multiple {x : c.Q} (hx : a.IntegralPoint x) (i : Fin p.dim) :
    IntegerMultiple a.scale (M.law.coord (c.rep x) i) := by
  refine a.indices.cases (P := fun l => IntegerMultiple a.scale (M.law.coord (c.rep x) l))
    ?_ ?_ i
  · rw [c.rep_pivot]; exact IntegerMultiple.zero _
  intro k
  obtain ⟨z,hz⟩ := hx k
  exact ⟨z,by rw [a.coord_val,hz]⟩

theorem rep_integral {x : c.Q} (hx : a.IntegralPoint x) : c.rep x ∈ M.lattice := by
  apply (c.size.integral _).mpr
  intro i
  obtain ⟨n,hn⟩ := (a.rep_multiple hx i).plain
  exact ⟨n,by simpa using hn⟩

theorem mul_multiple {q : c.RationalCurve} (ha : a.Clear q) {x y : M.G}
    (hx : ∀ i, IntegerMultiple a.scale (M.law.coord x i))
    (hy : ∀ i, IntegerMultiple a.scale (M.law.coord y i)) (i : Fin p.dim) :
    IntegerMultiple a.scale (M.law.coord (x*y) i) := by
  have hh : mulDen M*a.scale ∣ a.scale^2 := by
    rw [pow_two]
    exact mul_dvd_mul (by rw [ha]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) dvd_rfl
  have h := IntegerMultiple.correction c.size (mulDen_dvd M) hh hx hy i
  simpa only [sub_add_cancel] using (h.add (hy i)).add (hx i)

theorem mul_integral {q : c.RationalCurve} (ha : a.Clear q) {x y : c.Q}
    (hx : a.IntegralPoint x) (hy : a.IntegralPoint y) : a.IntegralPoint (x*y) := by
  let z := c.rep x*c.rep y
  have hh : mulDen M * (q.denominator*a.scale*c.a.natAbs) ∣ a.scale^2 := by
    apply dvd_of_eq
    rw [show a.scale = _ from ha]
    ring
  have hm := IntegerMultiple.correction c.size (mulDen_dvd M) hh
    (a.rep_multiple hx) (a.rep_multiple hy) c.j
  rw [c.rep_pivot,c.rep_pivot,sub_zero,sub_zero] at hm
  have ht : IntegerMultiple (q.denominator*a.scale) (c.time z) :=
    IntegerMultiple.divide c.active hm.neg
  have hv := a.mul_multiple ha (a.rep_multiple hx) (a.rep_multiple hy)
  intro i
  obtain ⟨n,hn⟩ := a.mul_multiple ha hv (q.multiple ht) (a.indices.keep i)
  have he := a.coord_val (x*y) i
  rw [c.rep_mul] at he
  exact ⟨n,mul_left_cancel₀ (Nat.cast_ne_zero.mpr a.pos.ne') (he.symm.trans hn)⟩

end VerticalChart
end SarnakK.PrimeTransfer
