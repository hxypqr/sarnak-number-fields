module

public import Mathlib

/-!
# Propagating the maximal denominator along retained edges

The additive group can be a vector space modulo its integral lattice.
The vertex labels are their classes in that group, so the integral
discrepancy in the terminal comparison disappears. The two edge labels
are retained separately, even when their endpoints agree.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrbitOrders
open scoped Classical

variable {G V α : Type} [AddCommGroup G]

/-- A two-sided inverse on elements annihilated by b. No inverse on
the ambient group or order assumption on other vertices is required. -/
def InvertsTorsion (b : ℕ) (L : G →+ G) : Prop :=
  ∃ R : G →+ G, ∀ x : G, b • x = 0 → R (L x) = x ∧ L (R x) = x

/-- Multiplication by a Bézout coefficient times the adjugate inverts
the label operator on the b-torsion subgroup. -/
theorem adjugate_inverse {d : ℤ} {b : ℕ} (hcop : IsCoprime d (b : ℤ))
    (L A : G →+ G) (hleft : ∀ x, A (L x) = d • x)
    (hright : ∀ x, L (A x) = d • x) : InvertsTorsion b L := by
  obtain ⟨s,t,hst⟩ := hcop
  let R : G →+ G := {
    toFun := fun x => s • A x
    map_zero' := by simp
    map_add' := fun x y => by simp [smul_add] }
  refine ⟨R, ?_⟩
  intro x hx
  have hb : (b : ℤ) • x = 0 := by simpa using hx
  have hs : s • d • x = x := by
    have h := congrArg (fun k : ℤ => k • x) hst
    simpa only [add_smul, mul_smul, hb, smul_zero, add_zero, one_smul] using h
  change s • A (L x) = x ∧ L (s • A x) = x
  rw [hleft, map_zsmul, hright]
  exact ⟨hs,hs⟩

theorem annihilated {x : G} {b : ℕ} (hx : addOrderOf x = b) : b • x = 0 := by
  have hd : addOrderOf x ∣ b := by simpa only [hx] using dvd_refl (addOrderOf x)
  rwa [addOrderOf_dvd_iff_nsmul_eq_zero] at hd

/-- The operator on the maximizing side is the only inverse needed
for this divisibility. In particular y need not yet be b-torsion. -/
theorem order_dvd_across_edge {x y : G} {b : ℕ} (hx : addOrderOf x = b)
    (L K : G →+ G) (hi : InvertsTorsion b L) (he : L x = K y) :
    b ∣ addOrderOf y := by
  obtain ⟨R,hR⟩ := hi
  have hr := (hR x (annihilated hx)).1
  rw [← hx, addOrderOf_dvd_iff_nsmul_eq_zero]
  calc
    _ = addOrderOf y • R (L x) := by rw [hr]
    _ = 0 := by
      rw [he, ← map_nsmul, ← map_nsmul, annihilated (x := y) rfl, map_zero, map_zero]

theorem maximal_order_step {x y : G} {b : ℕ} (hx : addOrderOf x = b)
    (hy : 0 < addOrderOf y) (hmax : addOrderOf y ≤ b)
    (L K : G →+ G) (hi : InvertsTorsion b L) (he : L x = K y) :
    addOrderOf y = b :=
  le_antisymm hmax (Nat.le_of_dvd hy (order_dvd_across_edge hx L K hi he))

variable (E : V → V → α → α → Prop) (d : α → ℤ)

/-- d is the determinant of the operator on the given degree. -/
def retained (b : ℕ) (x y : V) : Prop :=
  ∃ p q, E x y p q ∧ IsCoprime (d p) (b : ℤ) ∧ IsCoprime (d q) (b : ℤ)

theorem retained_reverse (hs : ∀ x y p q, E x y p q → E y x q p)
    {b : ℕ} {x y : V} (h : retained E d b x y) : retained E d b y x := by
  obtain ⟨p,q,he,hp,hq⟩ := h
  exact ⟨q,p,hs x y p q he,hq,hp⟩

variable (u : V → G) (L : α → G →+ G)

theorem component_order (S : Finset V) (hfin : ∀ x ∈ S, 0 < addOrderOf (u x))
    (hend : ∀ x y p q, E x y p q → y ∈ S)
    (hedge : ∀ x y p q, E x y p q → L q (u x) = L p (u y))
    {o : V} (ho : o ∈ S) {b : ℕ} (hb : addOrderOf (u o) = b)
    (hmax : ∀ y ∈ S, addOrderOf (u y) ≤ b)
    (hi : ∀ a, IsCoprime (d a) (b : ℤ) → InvertsTorsion b (L a))
    {y : V} (hy : Relation.ReflTransGen (retained E d b) o y) :
    y ∈ S ∧ addOrderOf (u y) = b := by
  induction hy with
  | refl => exact ⟨ho,hb⟩
  | tail _ hstep ih =>
    obtain ⟨p,q,he,_,hq⟩ := hstep
    have hy := hend _ _ p q he
    exact ⟨hy,maximal_order_step ih.2 (hfin _ hy) (hmax _ hy)
      (L q) (L p) (hi q hq) (hedge _ _ p q he)⟩

/-- Select the maximizing vertex before removing labels. Finite
additive order is required only at the vertices in S. -/
theorem maximal_component (S : Finset V) (hne : S.Nonempty)
    (hfin : ∀ x ∈ S, 0 < addOrderOf (u x))
    (hend : ∀ x y p q, E x y p q → y ∈ S)
    (hedge : ∀ x y p q, E x y p q → L q (u x) = L p (u y))
    (A : α → G →+ G) (hl : ∀ a x, A a (L a x) = d a • x)
    (hr : ∀ a x, L a (A a x) = d a • x) :
    ∃ o ∈ S, ∃ b : ℕ, 0 < b ∧ addOrderOf (u o) = b ∧
      (∀ y ∈ S, addOrderOf (u y) ≤ b) ∧
      ∀ y, Relation.ReflTransGen (retained E d b) o y → y ∈ S ∧ addOrderOf (u y) = b := by
  obtain ⟨o,ho,hm⟩ := Finset.exists_max_image S (fun x => addOrderOf (u x)) hne
  refine ⟨o,ho,addOrderOf (u o),hfin _ ho,rfl,hm,?_⟩
  exact fun _ hy => component_order E d u L S hfin hend hedge ho rfl hm
    (fun a hc => adjugate_inverse hc (L a) (A a) (hl a) (hr a)) hy

section Orbit
variable {A : Type} [CommGroup A] [MulAction A G]

/-- Only retained labels need an interpretation by the action. For
number fields the acting group is the unit group modulo b. -/
theorem orbit_step {b : ℕ} {o : V}
    (horder : ∀ y, Relation.ReflTransGen (retained E d b) o y → addOrderOf (u y) = b)
    (hedge : ∀ x y p q, E x y p q → L q (u x) = L p (u y))
    (a : α → A) (ha : ∀ p, IsCoprime (d p) (b : ℤ) → ∀ z, b • z = 0 → L p z = a p • z)
    {x y : V} {p q : α} (hx : Relation.ReflTransGen (retained E d b) o x)
    (he : E x y p q) (hp : IsCoprime (d p) (b : ℤ)) (hq : IsCoprime (d q) (b : ℤ)) :
    a q • u x = a p • u y := by
  have hy := horder y (hx.tail ⟨p,q,he,hp,hq⟩)
  rw [← ha q hq _ (annihilated (horder _ hx)), ← ha p hp _ (annihilated hy)]
  exact hedge _ _ _ _ he

theorem component_in_orbit {b : ℕ} {o : V}
    (horder : ∀ y, Relation.ReflTransGen (retained E d b) o y → addOrderOf (u y) = b)
    (hedge : ∀ x y p q, E x y p q → L q (u x) = L p (u y))
    (a : α → A) (ha : ∀ p, IsCoprime (d p) (b : ℤ) → ∀ z, b • z = 0 → L p z = a p • z)
    {y : V} (hy : Relation.ReflTransGen (retained E d b) o y) :
    ∃ w : A, w • u o = u y := by
  induction hy with
  | refl => exact ⟨1,one_smul _ _⟩
  | tail hx hstep ih =>
    obtain ⟨p,q,he,hp,hq⟩ := hstep
    obtain ⟨w,hw⟩ := ih
    have h := orbit_step E d u L horder hedge a ha hx he hp hq
    refine ⟨(a p)⁻¹ * (a q * w),?_⟩
    rw [mul_smul, mul_smul, hw, h, inv_smul_smul]

omit [AddCommGroup G] in
theorem class_eq_of_smul_eq {z : G} {s t : A} (h : s • z = t • z) :
    QuotientGroup.mk' (MulAction.stabilizer A z) s =
      QuotientGroup.mk' (MulAction.stabilizer A z) t := by
  apply QuotientGroup.eq.mpr
  change (s⁻¹ * t) • z = z
  rw [mul_smul, ← h, inv_smul_smul]

/-- Representatives may depend on the path. Modulo the stabilizer,
the edge equation is exact for every retained pair of labels. -/
theorem quotient_labels {b : ℕ} {o : V}
    (horder : ∀ y, Relation.ReflTransGen (retained E d b) o y → addOrderOf (u y) = b)
    (hedge : ∀ x y p q, E x y p q → L q (u x) = L p (u y))
    (a : α → A) (ha : ∀ p, IsCoprime (d p) (b : ℤ) → ∀ z, b • z = 0 → L p z = a p • z) :
    ∃ ξ : V → A ⧸ MulAction.stabilizer A (u o),
      (∀ x, Relation.ReflTransGen (retained E d b) o x →
        ∃ w : A, w • u o = u x ∧ QuotientGroup.mk' (MulAction.stabilizer A (u o)) w = ξ x) ∧
      ∀ x y p q, Relation.ReflTransGen (retained E d b) o x → E x y p q →
        IsCoprime (d p) (b : ℤ) → IsCoprime (d q) (b : ℤ) →
        QuotientGroup.mk' (MulAction.stabilizer A (u o)) (a q) * ξ x =
          QuotientGroup.mk' (MulAction.stabilizer A (u o)) (a p) * ξ y := by
  have hrep (x : V) : ∃ w : A,
      Relation.ReflTransGen (retained E d b) o x → w • u o = u x := by
    by_cases hx : Relation.ReflTransGen (retained E d b) o x
    · obtain ⟨w,hw⟩ := component_in_orbit E d u L horder hedge a ha hx
      exact ⟨w,fun _ => hw⟩
    · exact ⟨1,fun h => (hx h).elim⟩
  choose w hw using hrep
  refine ⟨fun x => QuotientGroup.mk' (MulAction.stabilizer A (u o)) (w x),
    fun x hx => ⟨w x,hw x hx,rfl⟩,?_⟩
  intro x y p q hx he hp hq
  have hy := hx.tail (show retained E d b x y from ⟨p,q,he,hp,hq⟩)
  rw [← map_mul, ← map_mul]
  apply class_eq_of_smul_eq
  rw [mul_smul, mul_smul, hw x hx, hw y hy]
  exact orbit_step E d u L horder hedge a ha hx he hp hq

end Orbit

end SarnakK.OrbitOrders
