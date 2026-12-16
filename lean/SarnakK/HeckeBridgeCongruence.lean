module

public import SarnakK.HeckeBridgeInverseMod

/-!
# Common denominators and congruences through polynomial operations
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
open MvPolynomial

variable {m q d D r : ℕ} {x y z w : ℝ}

/-- x and y have the given common denominator and congruent numerators. -/
def Cong (m q : ℕ) (x y : ℝ) : Prop :=
  ∃ a b : ℤ, (q:ℝ)*x = a ∧ (q:ℝ)*y = b ∧ (m:ℤ) ∣ a-b

namespace Cong

theorem same {a : ℤ} (ha : (q:ℝ)*x = a) : Cong m q x x :=
  ⟨a,a,ha,ha,by simp⟩

theorem zero : Cong m q 0 0 := same (a := 0) (by simp)

theorem one : Cong m 1 1 1 := same (a := 1) (by simp)

theorem add (h : Cong m q x y) (k : Cong m q z w) : Cong m q (x+z) (y+w) := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h
  obtain ⟨c,e,k₁,k₂,k₃⟩ := k
  refine ⟨a+c,b+e,by rw [mul_add,h₁,k₁,Int.cast_add],by rw [mul_add,h₂,k₂,Int.cast_add],?_⟩
  rw [add_sub_add_comm]
  exact dvd_add h₃ k₃

theorem mul (h : Cong m q x y) (k : Cong m r z w) : Cong m (q*r) (x*z) (y*w) := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h
  obtain ⟨c,e,k₁,k₂,k₃⟩ := k
  refine ⟨a*c,b*e,?_,?_,?_⟩
  · rw [Nat.cast_mul,mul_mul_mul_comm,h₁,k₁,Int.cast_mul]
  · rw [Nat.cast_mul,mul_mul_mul_comm,h₂,k₂,Int.cast_mul]
  rw [show a*c-b*e = (a-b)*c+b*(c-e) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h₃ _) (dvd_mul_of_dvd_right k₃ _)

theorem enlarge (h : Cong m q x y) (hd : q ∣ r) : Cong m r x y := by
  obtain ⟨k,rfl⟩ := hd
  simpa only [mul_one] using h.mul (same (q := k) (m := m) (x := 1) (a := k) (by simp))

theorem pow (h : Cong m q x y) (d : ℕ) : Cong m (q^d) (x^d) (y^d) := by
  induction d with
  | zero => simpa only [pow_zero] using one (m := m)
  | succ d ih => simpa only [pow_succ] using ih.mul h

theorem sum {I : Type} (s : Finset I) {f g : I → ℝ}
    (h : ∀ i ∈ s, Cong m q (f i) (g i)) : Cong m q (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero (m := m) (q := q)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prod {I : Type} (s : Finset I) {f g : I → ℝ} {u : I → ℕ}
    (h : ∀ i ∈ s, Cong m (u i) (f i) (g i)) :
    Cong m (∏ i ∈ s, u i) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one (m := m)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem integer (h : Cong m m x 0) (hm : 0 < m) : ∃ a : ℤ, x = a := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h
  have hb : b = 0 := by simpa using h₂.symm
  rw [hb,sub_zero] at h₃
  obtain ⟨k,hk⟩ := h₃
  refine ⟨k,mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne' : (m:ℝ) ≠ 0) ?_⟩
  rw [h₁,hk,Int.cast_mul,Int.cast_natCast]

end Cong

end Lifting
end SarnakK.PrimeTransfer.MarkWave
