module

public import SarnakK.PlaneKBSG

/-!
# Cauchy–Schwarz for collisions between arbitrary finite multisets
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

section Collision
variable {X Y Z : Type} [DecidableEq Z]

def collisions (A : Finset X) (B : Finset Y) (p : X → Z) (q : Y → Z) :=
  ((A ×ˢ B).filter fun t => p t.1 = q t.2).card

theorem collision_fibers {A : Finset X} (B : Finset Y) (p : X → Z) (q : Y → Z)
    {S : Finset Z} (hs : ∀ x ∈ A, p x ∈ S) :
    collisions A B p q = ∑ z ∈ S,
      (A.filter fun x => p x = z).card * (B.filter fun y => q y = z).card := by
  have hh : (↑((A ×ˢ B).filter fun t => p t.1 = q t.2) : Set (X × Y)).MapsTo
      (fun t => p t.1) S := fun _ ht => hs _ (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  rw [collisions,Finset.card_eq_sum_card_fiberwise hh]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.card_product]
  congr 1
  ext ⟨x,y⟩
  simp only [Finset.mem_filter,Finset.mem_product]
  grind

theorem collision_cs (A : Finset X) (B : Finset Y) (p : X → Z) (q : Y → Z) :
    collisions A B p q ^ 2 ≤ collisions A A p p * collisions B B q q := by
  let S := A.image p ∪ B.image q
  have ha (x) (hx : x ∈ A) : p x ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem p hx)
  have hb (y) (hy : y ∈ B) : q y ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem q hy)
  rw [collision_fibers _ _ _ ha,collision_fibers _ _ _ ha,collision_fibers _ _ _ hb]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq S
    (fun z => (A.filter fun x => p x = z).card) (fun z => (B.filter fun y => q y = z).card)

end Collision

variable [DecidableEq G]

theorem collision_energy (A B : Finset G) :
    collisions (A ×ˢ B) (A ×ˢ B) (fun t => t.1+t.2) (fun t => t.1+t.2) =
      A.addEnergy B := (Finset.addEnergy_eq_card_filter A B).symm

theorem collision_difference (A B : Finset G) :
    collisions (A ×ˢ A) (B ×ˢ B) (fun t => t.1-t.2) (fun t => t.2-t.1) =
      A.addEnergy B := by
  unfold collisions Finset.addEnergy
  congr 1
  refine Finset.filter_congr fun ⟨⟨a,b⟩,c,d⟩ _ => ?_
  change a-b = d-c ↔ a+c = b+d
  rw [sub_eq_sub_iff_add_eq_add,add_comm d b]

theorem collision_difference_self (A : Finset G) :
    collisions (A ×ˢ A) (A ×ˢ A) (fun t => t.1-t.2) (fun t => t.1-t.2) ≤
      A.addEnergy A := by
  rw [← collision_difference]
  unfold collisions
  apply Finset.card_le_card_of_injOn (fun t => (t.1,t.2.swap))
  · rintro ⟨⟨x,y⟩,u,v⟩ h
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_product,Prod.swap_prod_mk] at h ⊢
    tauto
  exact fun _ _ _ _ he => congrArg (fun z : (G × G) × G × G => (z.1,z.2.swap)) he

theorem collision_difference_rev (B : Finset G) :
    collisions (B ×ˢ B) (B ×ˢ B) (fun t => t.2-t.1) (fun t => t.2-t.1) ≤
      B.addEnergy B := by
  refine le_trans ?_ (collision_difference_self B)
  unfold collisions
  apply Finset.card_le_card
  intro t h
  have he := (Finset.mem_filter.mp h).2
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,by
    rw [← neg_inj,neg_sub,neg_sub]; exact he⟩

theorem energy_cs (A B : Finset G) : (A.addEnergy B)^2 ≤ A.addEnergy A * B.addEnergy B := by
  rw [← collision_difference]
  exact (collision_cs ..).trans (Nat.mul_le_mul
    (collision_difference_self A) (collision_difference_rev B))

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
