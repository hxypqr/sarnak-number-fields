module

public import SarnakK.RealizeKPhase

/-!
# The real Heisenberg group with a horizontal block of arbitrary rank
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Heisenberg
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

variable {r D : ℕ}

def pair (y x : Space r) := ∑ i, y i * x i

theorem pair_add_left (y z x : Space r) : pair (y+z) x = pair y x + pair z x := by
  simp only [pair,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem pair_add_right (x y z : Space r) : pair x (y+z) = pair x y + pair x z := by
  simp only [pair,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem pair_neg_left (y x : Space r) : pair (-y) x = -pair y x := by
  simp only [pair,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

theorem pair_neg_right (y x : Space r) : pair y (-x) = -pair y x := by
  simp only [pair,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem pair_zero_left (x : Space r) : pair 0 x = 0 := by simp [pair]
theorem pair_zero_right (y : Space r) : pair y 0 = 0 := by simp [pair]

theorem pair_sub_left (y z x : Space r) : pair (y-z) x = pair y x - pair z x := by
  rw [sub_eq_add_neg,pair_add_left,pair_neg_left,sub_eq_add_neg]

theorem pair_sub_right (x y z : Space r) : pair x (y-z) = pair x y - pair x z := by
  rw [sub_eq_add_neg,pair_add_right,pair_neg_right,sub_eq_add_neg]

@[ext] structure H (r : ℕ) where
  x : Space r
  y : Space r
  z : ℝ

instance : Group (H r) where
  mul a b := ⟨a.x+b.x,a.y+b.y,a.z+b.z+pair a.y b.x⟩
  one := ⟨0,0,0⟩
  inv a := ⟨-a.x,-a.y,-a.z+pair a.y a.x⟩
  mul_assoc a b c := by
    apply H.ext
    · exact add_assoc a.x b.x c.x
    · exact add_assoc a.y b.y c.y
    change a.z+b.z+pair a.y b.x+c.z+pair (a.y+b.y) c.x =
      a.z+(b.z+c.z+pair b.y c.x)+pair a.y (b.x+c.x)
    rw [pair_add_left,pair_add_right]
    abel
  one_mul a := by
    exact H.ext (zero_add a.x) (zero_add a.y) (show 0+a.z+pair 0 a.x = a.z by
      rw [pair_zero_left,add_zero,zero_add])
  mul_one a := by
    exact H.ext (add_zero a.x) (add_zero a.y) (show a.z+0+pair a.y 0 = a.z by
      rw [pair_zero_right,add_zero,add_zero])
  inv_mul_cancel a := by
    apply H.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    change -a.z+pair a.y a.x+a.z+pair (-a.y) a.x = 0
    rw [pair_neg_left]
    abel

theorem mul_inv (a b : H r) :
    a*b⁻¹ = ⟨a.x-b.x,a.y-b.y,a.z-b.z-pair (a.y-b.y) b.x⟩ := by
  apply H.ext
  · exact (sub_eq_add_neg ..).symm
  · exact (sub_eq_add_neg ..).symm
  change a.z+(-b.z+pair b.y b.x)+pair a.y (-b.x) = _
  simp only [pair_neg_right,pair_sub_left]
  abel

def embed (v : Fin r → ℤ) : Space r := fun i => v i

theorem embed_zero : embed (0 : Fin r → ℤ) = 0 := by funext; simp [embed]

theorem embed_add (v w : Fin r → ℤ) : embed (v+w) = embed v + embed w := by
  funext; simp [embed]

theorem embed_sub (v w : Fin r → ℤ) : embed (v-w) = embed v - embed w := by
  funext; simp [embed]

theorem pair_embed (v w : Fin r → ℤ) :
    pair (embed v) (embed w) = ((∑ i, v i*w i : ℤ):ℝ) := by
  simp only [pair,embed,Int.cast_sum,Int.cast_mul]

end SarnakK.Hecke.CoordinateInverse.Heisenberg
