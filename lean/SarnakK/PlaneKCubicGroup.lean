module

public import SarnakK.PlaneKHeisForm

/-!
# The group of translations and quadratic jets

Writing the last three coordinates as a polynomial P(t) of degree at
most two, the multiplication is (x,P)(y,Q) = (x+y,P(t+y)+Q(t)).
The coordinate for the quadratic part uses ordered pairs. This keeps
the whole multiplication law integral.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open Malcev PrimeTransfer Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

abbrev Mat (r : ℕ) := Fin r → Fin r → ℝ

theorem quad_mat_add (a b : Mat r) (x : Space r) :
    quad (a+b) x = quad a x + quad b x := by
  simp only [quad,bil,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem quad_mat_neg (a : Mat r) (x : Space r) : quad (-a) x = -quad a x := by
  simp only [quad,bil,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

theorem grad_mat_neg (a : Mat r) (x : Space r) : grad (-a) x = -grad a x := by
  ext i
  simp only [grad,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  abel

@[ext] structure H (r : ℕ) where
  x : Space r
  a : Mat r
  y : Space r
  z : ℝ

instance : Mul (H r) :=
  ⟨fun b c => ⟨b.x+c.x,b.a+c.a,b.y+c.y+grad b.a c.x,
    b.z+c.z+pair b.y c.x+quad b.a c.x⟩⟩

instance : One (H r) := ⟨⟨0,0,0,0⟩⟩

instance : Inv (H r) :=
  ⟨fun b => ⟨-b.x,-b.a,-b.y+grad b.a b.x,-b.z+pair b.y b.x-quad b.a b.x⟩⟩

theorem mul_x (b c : H r) : (b*c).x = b.x+c.x := rfl
theorem mul_a (b c : H r) : (b*c).a = b.a+c.a := rfl

def evalJet (b : H r) (t : Space r) := b.z + pair b.y t + quad b.a t

theorem eval_mul (b c : H r) (t : Space r) :
    evalJet (b*c) t = evalJet b (c.x+t) + evalJet c t := by
  change b.z+c.z+pair b.y c.x+quad b.a c.x + pair (b.y+c.y+grad b.a c.x) t +
    quad (b.a+c.a) t = _
  rw [evalJet,evalJet,pair_add_left,pair_add_left,quad_mat_add,pair_add_right,quad_add]
  abel

theorem eval_one (t : Space r) : evalJet 1 t = 0 := by
  change 0+pair 0 t+quad 0 t = 0
  simp [pair_zero_left,quad,bil]

theorem eval_zero (b : H r) : evalJet b 0 = b.z := by
  simp [evalJet,pair_zero_right,quad,bil]

theorem jet_ext {b c : H r} (hx : b.x = c.x) (ha : b.a = c.a)
    (he : ∀ t, evalJet b t = evalJet c t) : b = c := by
  have hz : b.z = c.z := by simpa only [eval_zero] using he 0
  refine H.ext hx ha (funext fun i => ?_) hz
  let e : Space r := fun j => if i=j then 1 else 0
  have h := he e
  rw [evalJet,evalJet,hz,ha] at h
  simpa [pair,e] using add_left_cancel (add_right_cancel h)

instance : Group (H r) where
  mul_assoc b c d := by
    refine jet_ext (add_assoc b.x c.x d.x) (add_assoc b.a c.a d.a) fun t => ?_
    simp only [eval_mul,mul_x,add_assoc]
  one_mul b := by
    refine jet_ext (zero_add b.x) (zero_add b.a) fun t => ?_
    rw [eval_mul,eval_one,zero_add]
  mul_one b := by
    refine jet_ext (add_zero b.x) (add_zero b.a) fun t => ?_
    rw [eval_mul,eval_one,add_zero,show (1 : H r).x = 0 from rfl,zero_add]
  inv_mul_cancel b := by
    apply H.ext
    · exact neg_add_cancel b.x
    · exact neg_add_cancel b.a
    · change -b.y+grad b.a b.x+b.y+grad (-b.a) b.x = 0
      rw [grad_mat_neg]
      abel
    change -b.z+pair b.y b.x-quad b.a b.x+b.z+pair (-b.y+grad b.a b.x) b.x +
      quad (-b.a) b.x = 0
    rw [quad_mat_neg,pair_add_left,pair_neg_left,grad_pair,quad]
    abel

theorem delta_x (b c : H r) : (b*c⁻¹).x = b.x-c.x := rfl

theorem eval_delta (b c : H r) (t : Space r) :
    evalJet (b*c⁻¹) (c.x+t) = evalJet b t - evalJet c t := by
  rw [eq_sub_iff_add_eq,← eval_mul,inv_mul_cancel_right]

end SarnakK.Hecke.CoordinateInverse.Cubic
