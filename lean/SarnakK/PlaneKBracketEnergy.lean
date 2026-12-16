module

public import SarnakK.PlaneKBracketCollision

/-!
# Extracting a single high-energy graph from mixed quadruples
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

variable [DecidableEq G] {A B C D : Finset G}

def mixed (A B C D : Finset G) :=
  collisions (A ×ˢ B) (C ×ˢ D) (fun t => t.1+t.2) (fun t => t.1+t.2)

theorem mixed_cs (A B C D : Finset G) :
    mixed A B C D ^ 2 ≤ A.addEnergy B * C.addEnergy D := by
  rw [← collision_energy,← collision_energy C]
  exact collision_cs ..

theorem energy_upper (ha : A.card ≤ N) (hb : B.card ≤ N) :
    A.addEnergy B ≤ N^3 := by
  have h : (A ×ˢ B ×ˢ A).card ≤ N^3 := by
    rw [Finset.card_product,Finset.card_product,pow_succ',sq]
    exact Nat.mul_le_mul ha (Nat.mul_le_mul hb ha)
  rw [Finset.addEnergy_eq_card_filter]
  refine le_trans ?_ h
  apply Finset.card_le_card_of_injOn (fun z => (z.1.1,z.1.2,z.2.1))
  · intro z hz
    obtain ⟨h,_⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_product.mp h).1).1,
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_product.mp h).1).2,
        (Finset.mem_product.mp (Finset.mem_product.mp h).2).1⟩⟩
  rintro ⟨⟨x,y⟩,u,v⟩ hx ⟨⟨x',y'⟩,u',v'⟩ hy he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  have hh : u+v = u+v' := (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2
  rw [add_left_cancel hh]

theorem mixed_fourth (A : Finset G) (hb : B.card ≤ N) (hc : C.card ≤ N) (hd : D.card ≤ N) :
    mixed A B C D ^ 4 ≤ A.addEnergy A * N^9 := by
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul]
  refine (Nat.pow_le_pow_left (mixed_cs ..) _).trans ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul ((energy_cs A B).trans
    (Nat.mul_le_mul_left _ (energy_upper hb hb))) (Nat.pow_le_pow_left (energy_upper hc hd) 2)).trans ?_
  exact le_of_eq (by ring)

theorem mixed_lower (hn : 0 < N) (hb : B.card ≤ N) (hc : C.card ≤ N) (hd : D.card ≤ N)
    (h : N^3 ≤ 2^k * mixed A B C D) :
    N^3 ≤ 2^(4*k) * A.addEnergy A := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N^9 by positivity)
  calc
    _ = (N^3)^4 := by ring
    _ ≤ (2^k * mixed A B C D)^4 := Nat.pow_le_pow_left h _
    _ = 2^(4*k) * mixed A B C D ^ 4 := by rw [mul_pow,← pow_mul,Nat.mul_comm k]
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (mixed_fourth A hb hc hd)

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
