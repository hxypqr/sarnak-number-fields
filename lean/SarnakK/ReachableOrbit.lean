module

public import SarnakK.OrbitOrders

/-!
# Quotient labels from an action defined only on the relevant subgroup

On a torus the unit action need only exist on the b-torsion subgroup.
Endpoints outside the reachable component need no group-valued label,
and are assigned arbitrary representatives.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrbitOrders

variable {V X J A : Type} [CommGroup A] [MulAction A X]

def joins (E : V → V → J → J → Prop) (x y : V) : Prop :=
  ∃ p q, E x y p q

theorem reachable_orbit (E : V → V → J → J → Prop) (o : V)
    (a : J → A) (u : V → X)
    (he : ∀ x y p q, Relation.ReflTransGen (joins E) o x → E x y p q →
      a q • u x = a p • u y) :
    ∃ ξ : V → A ⧸ MulAction.stabilizer A (u o), ∀ x y p q,
      Relation.ReflTransGen (joins E) o x → E x y p q →
      QuotientGroup.mk' (MulAction.stabilizer A (u o)) (a q) * ξ x =
        QuotientGroup.mk' (MulAction.stabilizer A (u o)) (a p) * ξ y := by
  have hr (y : V) (hy : Relation.ReflTransGen (joins E) o y) : ∃ w : A, w • u o = u y := by
    induction hy with
    | refl => exact ⟨1,one_smul _ _⟩
    | tail hx hxy ih =>
      obtain ⟨p,q,e⟩ := hxy
      obtain ⟨r,hr⟩ := ih
      refine ⟨(a p)⁻¹ * (a q * r),?_⟩
      rw [mul_smul, mul_smul, hr, he _ _ _ _ hx e, inv_smul_smul]
  have hrep (y : V) : ∃ w : A, Relation.ReflTransGen (joins E) o y → w • u o = u y := by
    by_cases hy : Relation.ReflTransGen (joins E) o y
    · obtain ⟨w,hw⟩ := hr y hy
      exact ⟨w,fun _ => hw⟩
    · exact ⟨1,fun h => (hy h).elim⟩
  choose w hw using hrep
  refine ⟨fun x => QuotientGroup.mk' (MulAction.stabilizer A (u o)) (w x),?_⟩
  intro x y p q hx e
  have hy := hx.tail (show joins E x y from ⟨p,q,e⟩)
  rw [← map_mul, ← map_mul]
  apply class_eq_of_smul_eq
  rw [mul_smul, mul_smul, hw x hx, hw y hy]
  exact he _ _ _ _ hx e

end SarnakK.OrbitOrders
