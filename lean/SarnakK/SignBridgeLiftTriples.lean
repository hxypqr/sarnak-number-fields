module

public import SarnakK.SignBridgeLiftFlags

/-!
# Counting the first transport exceptions by target and label
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

def failures (G : Graph V P) (R : ℕ → Point V P → Point V P → Prop)
    (i : ℕ) (e : Arrow V P) (a : Point V P) : Finset (Point V P) :=
  Finset.univ.filter fun b => accepts G e b ∧ R i a b ∧
    ¬ R (i+1) (send G e a) (send G e b)

def triples (G : Graph V P) (R : ℕ → Point V P → Point V P → Prop)
    (i : ℕ) (c : P) := flags G fun e => failures G R i e (source e c)

def neighbours (L : Point V P → Point V P → Prop) (a : Point V P) :=
  Finset.univ.filter fun b => L a b

theorem Frame.near (h : Frame G χ R L W k J) (a : Point V P) :
    (neighbours L a).card ≤ Fintype.card P * W := by
  have h₁ := card_flags_le (S := Finset.univ) (F := nearColumn L a)
    (fun p _ => h.cap a p)
  rw [Finset.card_univ] at h₁
  refine le_trans ?_ h₁
  apply Finset.card_le_card_of_injOn Prod.swap _ (Prod.swap_injective.injOn)
  intro b hb
  exact mem_flags.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2⟩⟩

theorem Frame.triples_bound (h : Frame G χ R L W k J) (c : P) {i : ℕ} (hi : i < 51) :
    (triples G R i c).card ≤ Fintype.card V * ((Fintype.card P*W)*(k*Fintype.card P)) := by
  let U (y : V) (b : Point V P) := (exceptional G (R i) (y,c) b).filter
    (fun _ => ¬R (i+1) (y,c) b)
  let A (y : V) := flags (neighbours L (y,c)) fun b => U y b ×ˢ (Finset.univ : Finset P)
  have hA (y) : (A y).card ≤ Fintype.card P*W*(k*Fintype.card P) := by
    refine le_trans (card_flags_le ?_) (Nat.mul_le_mul_right (k*Fintype.card P) (h.near (y,c)))
    intro b _
    rw [Finset.card_product,Finset.card_univ]
    refine Nat.mul_le_mul_right _ ?_
    by_cases hb : R (i+1) (y,c) b
    · simp [U,hb]
    exact (Finset.card_filter_le _ _).trans (h.transit i hi _ _ hb)
  have hc := card_flags_le (S := Finset.univ) (F := A) (fun y _ => hA y)
  rw [Finset.card_univ] at hc
  let f (a : Arrow V P × Point V P) := (a.1.2.1,send G a.1 a.2,a.1.2.2,a.1.1.2)
  refine le_trans (Finset.card_le_card_of_injOn f ?_ ?_) hc
  · rintro ⟨e,b⟩ h₀
    obtain ⟨he,hb⟩ := mem_flags.mp h₀
    obtain ⟨_,ha,hr,hn⟩ := Finset.mem_filter.mp hb
    change ¬R (i+1) (send G e (source e c)) (send G e b) at hn
    rw [h.toSimple.send_start he c] at hn
    refine mem_flags.mpr ⟨Finset.mem_univ _,mem_flags.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h.domino hi.le he ha hr⟩,Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,e.1.1,b.1,e.1.2,he,ha.sent.2,hr⟩,hn⟩
  · rintro ⟨e,a⟩ he ⟨g,b⟩ hg hfg
    obtain ⟨h₁,ha⟩ := mem_flags.mp he
    obtain ⟨h₂,hb⟩ := mem_flags.mp hg
    simp only [f,Prod.mk.injEq] at hfg
    obtain ⟨hy,heq,hp,hq⟩ := hfg
    have eg := h.toSimple.edge_eq_of_marks h₁ h₂ hy hq hp
    change e = g at eg
    subst g
    exact Prod.ext rfl (h.toSimple.send_injective (Finset.mem_filter.mp ha).2.1
      (Finset.mem_filter.mp hb).2.1 heq)

end SarnakK.SimLift
