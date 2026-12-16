module

public import SarnakK.RealizeKStepMask

/-!
# Exact integer geometry of a supported parallelogram

Lifting its four vertices recovers the integer additive quadruple and
the shift of the two translated test words without any congruence
ambiguity.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Step

variable {N : ℕ} {H : Finset (G N)} {w : G N → ℤ → ℂ} {d k h x : G N}

structure Active (H : Finset (G N)) (d k h x : G N) : Prop where
  i : h ∈ H
  j : h+d ∈ H
  l : h+k ∈ H
  m : h+k+d ∈ H
  root : inside x
  other : inside (x + -k)
  first : inside (x+h)
  second : inside (x+(h+d))

theorem parallelogram_support
    (hp : Derivative.parallelogram (mask H w) d k h x ≠ 0) : Active H d k h x := by
  simp only [Derivative.parallelogram,Derivative.difference,ne_eq,mul_eq_zero,
    map_eq_zero,not_or] at hp
  have hi := mask_support hp.2.2
  have hj := mask_support hp.2.1
  have hl := mask_support hp.1.2
  have hm := mask_support hp.1.1
  exact ⟨hi.1,hj.1,hl.1,hm.1,hi.2.1,hl.2.1,hi.2.2,hj.2.2⟩

theorem Active.third (a : Active H d k h x) : inside (x + -k + (h+k)) := by
  rw [show x + -k + (h+k) = x+h by abel]
  exact a.first

theorem Active.fourth (a : Active H d k h x) : inside (x + -k + (h+k+d)) := by
  rw [show x + -k + (h+k+d) = x+(h+d) by abel]
  exact a.second

theorem Active.translation (a : Active H d k h x) :
    point (x + -k) = point x + shift h - shift (h+k) := by
  have he := point_add a.other a.third
  rw [show x + -k + (h+k) = x+h by abel,point_add a.root a.first] at he
  exact eq_sub_of_add_eq he.symm

theorem Active.relation (a : Active H d k h x) :
    shift (h+k+d) = shift (h+d) + shift (h+k) - shift h := by
  have he := point_add a.other a.fourth
  rw [show x + -k + (h+k+d) = x+(h+d) by abel,point_add a.root a.second,
    a.translation] at he
  omega

def overlap (N : ℕ) (i j l n : ℤ) : Prop :=
  n ∈ positiveInterval N ∧ n+i ∈ positiveInterval N ∧
    n+j ∈ positiveInterval N ∧ n+i-l ∈ positiveInterval N

theorem Active.overlap (a : Active H d k h x) :
    Step.overlap N (shift h) (shift (h+d)) (shift (h+k)) (point x) := by
  refine ⟨(point_inside a.root).1,?_,?_,?_⟩
  · rw [← point_add a.root a.first]
    exact (point_inside a.first).1
  · rw [← point_add a.root a.second]
    exact (point_inside a.second).1
  rw [← a.translation]
  exact (point_inside a.other).1

theorem active_of_overlap {n : ℤ} (hi : h ∈ H) (hj : h+d ∈ H) (hl : h+k ∈ H)
    (hm : h+k+d ∈ H) (hv : ∀ t ∈ H, valid t)
    (ho : overlap N (shift h) (shift (h+d)) (shift (h+k)) n) :
    Active H d k h (modMap N n) := by
  refine ⟨hi,hj,hl,hm,⟨n,ho.1,rfl⟩,?_,(inside_mod_add ho.1 (hv _ hi)).mpr ho.2.1,
    (inside_mod_add ho.1 (hv _ hj)).mpr ho.2.2.1⟩
  exact ⟨_,ho.2.2.2,by rw [map_sub,map_add,(shift_valid (hv _ hi)).2,
    (shift_valid (hv _ hl)).2]; abel⟩

end SarnakK.Hecke.CoordinateInverse.Step
