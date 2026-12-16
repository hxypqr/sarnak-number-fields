module

public import SarnakK.SignBridgeLiftList

/-!
# Loss from irregular points and marked source labels
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

def irregular (G : Graph V P) (B : Finset (Point V P)) (c : P) :=
  G.filter fun e => source e c ∈ B

def markedSource (G : Graph V P) (χ : P → ℕ) (X : V → Finset ℕ) :=
  G.filter fun e => χ e.1.2 ∈ X e.1.1

theorem Simple.irregular_bound (h : Simple G) (B : Finset (Point V P)) :
    (flags Finset.univ (irregular G B)).card ≤ B.card * Fintype.card P^2 := by
  let f (ce : P × Arrow V P) := (source ce.2 ce.1,ce.2.1.2,ce.2.2.2)
  have hn : (B ×ˢ (Finset.univ : Finset (P × P))).card = B.card * Fintype.card P^2 :=
    by simp [sq]
  rw [← hn]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro ce he
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (mem_flags.mp he).2).2,Finset.mem_univ _⟩
  rintro ⟨c,e⟩ he ⟨d,g⟩ hg hf
  simp only [f,source,Prod.mk.injEq] at hf
  exact Prod.ext hf.1.2 (h.edge_eq (Finset.mem_filter.mp (mem_flags.mp he).2).1
    (Finset.mem_filter.mp (mem_flags.mp hg).2).1 hf.1.1 hf.2.1 hf.2.2)

theorem Simple.marked_bound (h : Simple G) {d b : ℕ} {X : V → Finset ℕ}
    (hχ : colourCap χ d Finset.univ) (hX : ∀ x, (X x).card ≤ b) :
    (markedSource G χ X).card ≤ Fintype.card V * (b*d) * Fintype.card P := by
  let U := flags Finset.univ fun x => Finset.univ.filter fun q => χ q ∈ X x
  have hu : U.card ≤ Fintype.card V*(b*d) := by
    rw [← Finset.card_univ]
    apply card_flags_le
    intro x _
    convert (colourCap_marked hχ (X x)).trans (Nat.mul_le_mul_right d (hX x)) using 1
    congr 3
  let f (e : Arrow V P) := (e.1,e.2.2)
  refine le_trans (Finset.card_le_card_of_injOn (t := U ×ˢ (Finset.univ : Finset P)) f ?_ ?_) ?_
  · intro e he
    exact Finset.mem_product.mpr ⟨mem_flags.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩⟩,Finset.mem_univ _⟩
  · intro e he g hg hf
    have h₁ := congrArg Prod.fst hf
    have h₂ := congrArg Prod.snd hf
    exact h.edge_eq (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hg).1
      (congrArg Prod.fst h₁) (congrArg Prod.snd h₁) h₂
  rw [Finset.card_product,Finset.card_univ]
  exact Nat.mul_le_mul_right _ hu

end SarnakK.SimLift
