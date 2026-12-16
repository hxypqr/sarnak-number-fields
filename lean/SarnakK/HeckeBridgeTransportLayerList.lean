module

public import SarnakK.HeckeBridgeTransportLayer

/-!
# Transport of projected decompositions through a graded section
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

variable [Fintype D] {R : D → Type} [∀ d, Fintype (R d)]
    {A : Type} [AddCommGroup A] {U V H' : Subgroup G}
    {ρ b : ℝ} {N : ℕ} {x : G}
    {L : ∀ d, R d → G →* G} {M : ∀ d, R d → A →+ A}

/-- The two classes may use different scales for local and global paths. -/
structure Sizes (X : Type) where
  smooth : X → Prop
  rational : X → Prop

/-- On an additive quotient the global splitting has to match both
prescribed local factors exactly, in every polynomial degree. -/
structure Splittings (ρ : ℝ) (M : ∀ d, R d → A →+ A) (x : A)
    (s t : Sizes A) (N : ℕ) (b : ℝ) where
  I : Type
  [finite : Fintype I]
  card : Fintype.card I ≤ N
  left : I → A
  right : I → A
  small : ∀ i, t.smooth (left i)
  rat : ∀ i, t.rational (right i)
  split : ∀ i, x = left i + right i
  exceptional : ∀ d, R d → Prop
  budget : density ρ exceptional ≤ b
  cover : ∀ d r, ¬ exceptional d r → ∀ a z, s.smooth a → s.rational z →
    M d r x = a + z → ∃ i, M d r (left i) = a ∧ M d r (right i) = z

attribute [instance] Splittings.finite

/-- Bounds for projection, the graded section, and products with
the lifted global factors. -/
structure SectionBounds (c : Layer U V A) (L : ∀ d, R d → G →* G)
    (M : ∀ d, R d → A →+ A) (s t w : Sizes G) (p q : Sizes A) : Prop where
  preserves : ∀ d r, ∀ x ∈ U, L d r x ∈ U
  commute : ∀ d r, ∀ x ∈ U, c.proj (L d r x) = M d r (c.proj x)
  small : ∀ x ∈ U, s.smooth x → p.smooth (c.proj x)
  rat : ∀ x ∈ U, s.rational x → p.rational (c.proj x)
  left : ∀ y, q.smooth y → t.smooth (c.lift y)
  right : ∀ y, q.rational y → t.rational (c.lift y)
  leftChange : ∀ d r a z, t.smooth a → s.smooth z → w.smooth ((L d r a)⁻¹ * z)
  rightChange : ∀ d r a z, t.rational a → s.rational z → w.rational (z * (L d r a)⁻¹)

variable {s t w : Sizes G} {p q : Sizes A} {c : Layer U V A}

def Splittings.table (a : Splittings ρ M (c.proj x) p q N b)
    (h : SectionBounds c L M s t w p q) (hle : H' ≤ V) (hx : x ∈ U) :
    Table ρ L x (Decomposition U H' s.smooth s.rational)
      (Decomposition V H' w.smooth w.rational) (Decomposition U V t.smooth t.rational) N b where
  I := a.I
  card := a.card
  value i := c.raise (a.left i) (a.right i)
  good i := c.raise_valid hx (a.split i) (h.left _ (a.small i)) (h.right _ (a.rat i))
  exceptional := a.exceptional
  budget := a.budget
  cover := by
    intro d r he u hu
    have hs := c.split hle (h.preserves d r x hx) hu
    rw [h.commute d r _ hx] at hs
    obtain ⟨i,hi,hj⟩ := a.cover d r he _ _ (h.small _ hu.left hu.small)
      (h.rat _ hu.right hu.rat) hs
    let z := c.raise (a.left i) (a.right i)
    have h₁ : z.left ∈ U := c.mem _
    have h₂ : z.right ∈ U := c.mem _
    obtain ⟨hl,hr⟩ := c.error_mem (q := z) (h.preserves d r _ h₁) (h.preserves d r _ h₂)
      hu.left hu.right (by rw [h.commute d r _ h₁]; simpa only [z,Layer.raise,c.section_proj] using hi)
      (by rw [h.commute d r _ h₂]; simpa only [z,Layer.raise,c.section_proj] using hj)
    refine ⟨i,hl,hr,h.leftChange d r _ _ (h.left _ (a.small i)) hu.small,
      h.rightChange d r _ _ (h.right _ (a.rat i)) hu.rat,?_⟩
    rw [Pair.error_decomposition]
    exact hu.inside
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
