module

public import SarnakK.HeckeBridgeOuterPair

/-!
# Composition of finite transport lists with simultaneous exceptional-set accounting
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
variable {L : ∀ d, R d → G →* G}

/-- A finite list and a single exceptional set, both defined before
the local pair is supplied. An empty list is permitted. -/
structure Table (ρ : ℝ) (L : ∀ d, R d → G →* G) (x : G)
    (P Q : G → Pair G → Prop) (valid : G → Pair G → Prop)
    (N : ℕ) (b : ℝ) where
  I : Type
  [finite : Fintype I]
  card : Fintype.card I ≤ N
  value : I → Pair G
  good : ∀ i, valid x (value i)
  exceptional : ∀ d, R d → Prop
  budget : density ρ exceptional ≤ b
  cover : ∀ d r, ¬ exceptional d r → ∀ p,
    P (L d r x) p → ∃ i, Q (L d r ((value i).modify x)) ((value i).error p (L d r))

attribute [instance] Table.finite

namespace Table
variable {ρ b b' : ℝ} {x : G} {P Q W U V T : G → Pair G → Prop} {N M : ℕ}

def compose (a : Table ρ L x P Q U N b)
    (c : ∀ i, Table ρ L ((a.value i).modify x) Q W V M b')
    (hρ : 0 ≤ ρ) (hb : 0 ≤ b')
    (h : ∀ p q, U x p → V (p.modify x) q → T x (p.combine q)) :
    Table ρ L x P W T (N*M) (b+N*b') where
  I := Σ i, (c i).I
  card := by
    rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum (fun i _ => (c i).card)).trans ?_
    simpa using Nat.mul_le_mul_right M a.card
  value j := (a.value j.1).combine ((c j.1).value j.2)
  good j := h _ _ (a.good j.1) ((c j.1).good j.2)
  exceptional d r := a.exceptional d r ∨ ∃ i, (c i).exceptional d r
  budget := by
    refine (LiftProblem.density_or hρ _ _).trans (add_le_add a.budget ?_)
    refine (density_union hρ (fun i => (c i).exceptional)).trans ?_
    refine (Finset.sum_le_sum (fun i _ => (c i).budget)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a.card) hb
  cover := by
    intro d r he p hp
    obtain ⟨i,hi⟩ := a.cover d r (fun t => he (Or.inl t)) p hp
    obtain ⟨j,hj⟩ := (c i).cover d r (fun t => he (Or.inr ⟨i,t⟩)) _ hi
    refine ⟨⟨i,j⟩,?_⟩
    simpa only [Pair.combine_modify,Pair.combine_error] using hj

end Table
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
