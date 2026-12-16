module

public import SarnakK.SignBridgeLiftDefects
public import SarnakK.SignBridgeLiftMarks
public import SarnakK.SignBridgeLiftExceptions

/-!
# Symmetric deletion of the four exceptional sets
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

variable {r m t : ℕ} {D : CoverList R r k m} {c : P} {X : V → Finset ℕ} {a : ℝ}

def excluded (G : Graph V P) (χ : P → ℕ) (X : V → Finset ℕ)
    (D : CoverList R r k m) (t : ℕ) (a : ℝ) (c : P) :=
  irregular G D.bad c ∪ markedSource G χ X ∪ uncounted G R t c ∪ uncovered G D a c

def retained (G : Graph V P) (χ : P → ℕ) (X : V → Finset ℕ)
    (D : CoverList R r k m) (t : ℕ) (a : ℝ) (c : P) :=
  G.filter (fun e => e ∉ excluded G χ X D t a c ∧ e.swap ∉ excluded G χ X D t a c)

theorem Simple.retained (h : Simple G) : Simple (retained G χ X D t a c) := by
  refine ⟨fun x y z hy hz => h.unique x y z (Finset.mem_filter.mp hy).1
    (Finset.mem_filter.mp hz).1,?_⟩
  intro x y he
  obtain ⟨he,h₁,h₂⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨h.symmetric x y he,h₂,h₁⟩

theorem retained_sub : retained G χ X D t a c ⊆ G := Finset.filter_subset _ _

theorem retained_mem {e : Arrow V P} (he : e ∈ retained G χ X D t a c) :
    e ∈ G ∧ source e c ∉ D.bad ∧ χ e.1.2 ∉ X e.1.1 ∧
      GoodCounts G R t c e ∧ Covered G D a c e := by
  obtain ⟨hg,h,_⟩ := Finset.mem_filter.mp he
  simp only [excluded,Finset.mem_union,irregular,markedSource,uncounted,uncovered,
    Finset.mem_filter,hg,true_and,not_or,not_not] at h
  exact ⟨hg,h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem retained_cost (G : Graph V P) (χ : P → ℕ) (X : V → Finset ℕ)
    (D : CoverList R r k m) (t : ℕ) (a : ℝ) (c : P) :
    ((G \ retained G χ X D t a c).card:ℝ) ≤
      2*((irregular G D.bad c).card + (markedSource G χ X).card +
        (uncounted G R t c).card + (uncovered G D a c).card : ℝ) := by
  let T := excluded G χ X D t a c
  have hs : G \ retained G χ X D t a c ⊆ T ∪ T.image Prod.swap := by
    intro e he
    obtain ⟨he,h⟩ := Finset.mem_sdiff.mp he
    by_cases h₁ : e ∈ T
    · exact Finset.mem_union.mpr (Or.inl h₁)
    have h₂ : e.swap ∈ T := Classical.byContradiction fun hn => h (Finset.mem_filter.mpr ⟨he,h₁,hn⟩)
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨e.swap,h₂,rfl⟩))
  have hb := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le T.card))
  have ht : T.card ≤ (irregular G D.bad c).card + (markedSource G χ X).card +
      (uncounted G R t c).card + (uncovered G D a c).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
  rw [two_mul]
  exact_mod_cast hb.trans (Nat.add_le_add ht ht)

end SarnakK.SimLift
