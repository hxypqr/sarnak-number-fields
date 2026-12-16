module

public import SarnakK.HeckeBridgeTransportTable

/-!
# Abelian quotients of path groups in the transport induction
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
variable {G H D : Type} [Group G] [Group H]

variable {A : Type} [AddCommGroup A] {U V H' : Subgroup G}

/-- A projection restricted to U with kernel V. The section need
not preserve multiplication. -/
structure Layer (U V : Subgroup G) (A : Type) [AddCommGroup A] where
  sub : V ≤ U
  proj : G → A
  mul : ∀ x ∈ U, ∀ y ∈ U, proj (x*y) = proj x + proj y
  kernel : ∀ x ∈ U, proj x = 0 ↔ x ∈ V
  lift : A → G
  mem : ∀ a, lift a ∈ U
  section_proj : ∀ a, proj (lift a) = a

/-- An admissible local decomposition with both outer factors in U
and middle factor in H'. -/
structure Decomposition (U H' : Subgroup G) (smooth rational : G → Prop)
    (x : G) (p : Pair G) : Prop where
  left : p.left ∈ U
  right : p.right ∈ U
  small : smooth p.left
  rat : rational p.right
  inside : p.modify x ∈ H'

namespace Layer
variable (c : Layer U V A)
    {s r : G → Prop} {x : G} {p : Pair G}

theorem one : c.proj 1 = 0 := (c.kernel _ U.one_mem).mpr V.one_mem

theorem inv (hx : x ∈ U) : c.proj x⁻¹ = -c.proj x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← c.mul _ (U.inv_mem hx) _ hx,inv_mul_cancel,c.one]

theorem modify (hx : x ∈ U) (hl : p.left ∈ U) (hr : p.right ∈ U) :
    p.modify x ∈ V ↔ c.proj x = c.proj p.left + c.proj p.right := by
  rw [Pair.modify,← c.kernel _ (U.mul_mem (U.mul_mem (U.inv_mem hl) hx) (U.inv_mem hr)),
    c.mul _ (U.mul_mem (U.inv_mem hl) hx) _ (U.inv_mem hr),
    c.mul _ (U.inv_mem hl) _ hx,c.inv hl,c.inv hr,add_neg_eq_zero,neg_add_eq_iff_eq_add]

theorem split (h : H' ≤ V) (hx : x ∈ U) (hp : Decomposition U H' s r x p) :
    c.proj x = c.proj p.left + c.proj p.right :=
  (c.modify hx hp.left hp.right).mp (h hp.inside)

def raise (a b : A) : Pair G := ⟨c.lift a,c.lift b⟩

theorem raise_valid (hx : x ∈ U) {a b : A} (he : c.proj x = a + b)
    (hs : s (c.lift a)) (hr : r (c.lift b)) :
    Decomposition U V s r x (c.raise a b) := by
  refine ⟨c.mem _,c.mem _,hs,hr,(c.modify hx (c.mem a) (c.mem b)).mpr ?_⟩
  simpa only [raise,c.section_proj] using he

theorem error_mem {q : Pair G} {L : G →* G}
    (hl : L q.left ∈ U) (hr : L q.right ∈ U) (p₁ : p.left ∈ U) (p₂ : p.right ∈ U)
    (he : c.proj (L q.left) = c.proj p.left) (he' : c.proj (L q.right) = c.proj p.right) :
    (q.error p L).left ∈ V ∧ (q.error p L).right ∈ V := by
  constructor
  · apply (c.kernel _ (U.mul_mem (U.inv_mem hl) p₁)).mp
    rw [c.mul _ (U.inv_mem hl) _ p₁,c.inv hl,he,neg_add_cancel]
  apply (c.kernel _ (U.mul_mem p₂ (U.inv_mem hr))).mp
  rw [c.mul _ p₂ _ (U.inv_mem hr),c.inv hr,he',add_neg_cancel]

end Layer
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
