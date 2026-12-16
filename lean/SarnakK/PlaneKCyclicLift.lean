module

public import SarnakK.PlaneKCyclicForm
public import SarnakK.RealizeKCyclic

/-!
# Lifting a shifted cyclic parameter along the integers
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Malcev Heisenberg
open scoped Classical BigOperators

variable {r D N : ℕ} {σ : ℝ} {f : ℤ → ℝ}
local notation "G" => ZMod (2*N)

theorem translate_lift (y : G) (v : G → Space r)
    (ha : ∀ x z i, ∃ k : ℤ, v (x+z) i = v x i + v z i + (k:ℝ)) (n : ℤ) :
    ∃ k : Fin r → ℤ, v (modMap N n - y) = (n:ℝ) • v 1 + v (-y) + embed k := by
  have hs (x : ℤ) : ∃ k : Fin r → ℤ, v (modMap N (x+1)-y) =
      v (modMap N x-y) + v 1 + embed k := by
    choose k hk using ha (modMap N x-y) 1
    refine ⟨k,?_⟩
    rw [map_add,show modMap N 1 = 1 by simp [modMap],add_sub_right_comm]
    exact funext hk
  induction n using Int.induction_on with
  | zero =>
    refine ⟨0,?_⟩
    rw [map_zero,zero_sub,Int.cast_zero,zero_smul,zero_add,embed_zero,add_zero]
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := hs n
    refine ⟨k+l,?_⟩
    rw [hl,hk,Int.cast_add,Int.cast_one,add_smul,one_smul,embed_add]
    abel
  | pred n ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := hs (-(n:ℤ)-1)
    rw [sub_add_cancel,hk] at hl
    refine ⟨k-l,?_⟩
    rw [Int.cast_sub,Int.cast_one,sub_smul,one_smul,embed_sub]
    have h := eq_sub_of_add_eq (eq_sub_of_add_eq hl.symm)
    rw [h]
    abel

variable [NeZero N]

theorem shifted_weight (y : G) (w : G → ℂ) (f : ℤ → ℝ) :
    (𝔼 z, cyclic N f (y+z) * w z) =
      (𝔼 n ∈ positiveInterval N, (f n:ℂ) * w (modMap N n-y))/2 := by
  let u := fun n => (f n:ℂ) * w (modMap N n-y)
  have he (x : G) : cyclic N f x * w (x-y) =
      extendZero (positiveInterval N) (modMap N) u x := by
    by_cases hx : ∃ n ∈ positiveInterval N, modMap N n = x
    · obtain ⟨n,hn,rfl⟩ := hx
      unfold cyclic
      rw [extendZero_apply (preserved _) _ hn,extendZero_apply (preserved _) _ hn]
    simp [cyclic,extendZero,hx]
  calc
    _ = 𝔼 x, cyclic N f x * w (x-y) := by
      refine Fintype.expect_equiv (Equiv.addLeft y) _ _ fun z => ?_
      change cyclic N f (y+z) * w z = cyclic N f (y+z) * w (y+z-y)
      rw [add_sub_cancel_left]
    _ = _ := by
      simp only [he,Finset.card_univ,Finset.expect_eq_sum_div_card,
        extendZero_sum (preserved N),positive_card,ZMod.card,Nat.cast_mul,Nat.cast_ofNat]
      change (∑ n ∈ positiveInterval N, u n) / _ = (∑ n ∈ positiveInterval N, u n) / _ / _
      ring

end SarnakK.Hecke.CoordinateInverse.Derivative
