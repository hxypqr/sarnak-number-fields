module

public import SarnakK.SignBridgeLiftConflicts

/-!
# Turning two global counts into row and pair estimates for every local cluster
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

def successful (G : Graph V P) (e : Arrow V P) (A : Finset (Point V P)) :=
  A.filter (accepts G e)

def agree (G : Graph V P) (R : ℕ → Point V P → Point V P → Prop)
    (i : ℕ) (e : Arrow V P) (a b : Point V P) :=
  R (i+1) (send G e a) (send G e b)

def measured (G : Graph V P) (R : ℕ → Point V P → Point V P → Prop)
    (i t : ℕ) (c : P) (e : Arrow V P) :=
  4*(failures G R i e (source e c)).card ≤ t ∧
  8*(conflicts G R i c e).card ≤ t^2

variable {e : Arrow V P} {c : P} {A : Finset (Point V P)} {i t : ℕ}

theorem agree_filter (ha : Clique (R i) A) {a : Point V P} (hx : a ∈ A) :
    ((successful G e A).filter fun b => ¬agree G R i e a b) ⊆ failures G R i e a := by
  intro b hb
  obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hb
  obtain ⟨hy,h⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,ha a hx b hy,hb⟩

theorem measured.estimates (h : measured G R i t c e) (ha : Clique (R i) A)
    (hx : source e c ∈ A) (ht : t ≤ (successful G e A).card) :
    let U := successful G e A
    4*(U.filter fun b => ¬agree G R i e (source e c) b).card ≤ U.card ∧
    8*(∑ a ∈ U, (U.filter fun b => ¬agree G R i e a b).card) ≤ U.card^2 := by
  intro U
  refine ⟨(Nat.mul_le_mul_left _ (Finset.card_le_card (agree_filter ha hx))).trans
    (h.1.trans ht),?_⟩
  have hs : flags U (fun a => U.filter fun b => ¬agree G R i e a b) ⊆
      conflicts G R i c e := by
    intro ab hab
    obtain ⟨hx',hy⟩ := mem_flags.mp hab
    obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hx'
    exact mem_flags.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg,ha _ hx _ hm⟩,
      agree_filter ha hm hy⟩
  rw [← card_flags]
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hs)).trans
    (h.2.trans (Nat.pow_le_pow_left ht 2))

theorem Frame.transport_common (h : Frame G χ R L W k J) (hi : i+1 < 51)
    (ht : 2*k ≤ (successful G e A).card) (a b : Point V P)
    (hs : (successful G e A).card ≤
      2*((successful G e A).filter fun z => agree G R i e a z ∧ agree G R i e b z).card) :
    R (i+2) (send G e a) (send G e b) := by
  let U := (successful G e A).filter fun z => agree G R i e a z ∧ agree G R i e b z
  have hf : Set.InjOn (send G e) ↑U := fun _ hx _ hy he =>
    h.toSimple.send_injective (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2 he
  refine h.common (i+1) hi _ _ (U.image (send G e)) ?_ ?_
  · rw [Finset.card_image_iff.mpr hf]
    exact Nat.le_of_mul_le_mul_left (ht.trans hs) (by decide)
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  exact (Finset.mem_filter.mp hw).2

end SarnakK.SimLift
