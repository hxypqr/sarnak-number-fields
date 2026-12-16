module

public import SarnakK.SignBridgeLiftTriples

/-!
# Second transport exceptions by a labelled reindexing of the first count
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

def subsidiary (G : Graph V P) (R : ℕ → Point V P → Point V P → Prop)
    (i : ℕ) (e : Arrow V P) (c : P) : Finset (Point V P) :=
  Finset.univ.filter fun a => accepts G e a ∧ R i (source e c) a

def conflicts (G : Graph V P) (R : ℕ → Point V P → Point V P → Prop)
    (i : ℕ) (c : P) (e : Arrow V P) :=
  flags (subsidiary G R i e c) (failures G R i e)

def secondEdge (G : Graph V P) (e : Arrow V P) (a : Point V P) : Arrow V P :=
  ((a.1,e.1.2),((send G e a).1,e.2.2))

theorem second_triple {i : ℕ} {c : P} {e : Arrow V P} {a b : Point V P}
    (h : (a,b) ∈ conflicts G R i c e) :
    (secondEdge G e a,b) ∈ triples G R i a.2 := by
  obtain ⟨ha,hb⟩ := mem_flags.mp h
  have hs : accepts G e a := (Finset.mem_filter.mp ha).2.1
  refine mem_flags.mpr ⟨hs.sent.2,?_⟩
  have he : source (secondEdge G e a) a.2 = a := rfl
  change b ∈ failures G R i (secondEdge G e a) (source (secondEdge G e a) a.2)
  rw [he,failures,send_eq_of_labels G (e := secondEdge G e a) (f := e) rfl rfl,
    accepts_eq_of_labels G (e := secondEdge G e a) (f := e) rfl rfl]
  exact hb

set_option maxHeartbeats 850000 in
theorem Frame.conflicts_bound (h : Frame G χ R L W k J) (c : P) {i : ℕ} (hi : i < 51) :
    (flags G (conflicts G R i c)).card ≤ Fintype.card P *
      (Fintype.card V * ((Fintype.card P*W)*(k*Fintype.card P)) * W) := by
  let U (d : P) := flags (triples G R i d) fun f => nearColumn L (source f.1 d) c
  have hU (d : P) : (U d).card ≤
      Fintype.card V * ((Fintype.card P*W)*(k*Fintype.card P)) * W :=
    (card_flags_le (fun _ _ => h.cap _ _)).trans (Nat.mul_le_mul_right _ (h.triples_bound d hi))
  have h₀ := card_flags_le (S := Finset.univ) (F := U) (fun d _ => hU d)
  rw [Finset.card_univ] at h₀
  let f (a : Arrow V P × Point V P × Point V P) :=
    (a.2.1.2,(secondEdge G a.1 a.2.1,a.2.2),a.1.1.1)
  refine le_trans (Finset.card_le_card_of_injOn f ?_ ?_) h₀
  · rintro ⟨e,a,b⟩ hg
    obtain ⟨_,hh⟩ := mem_flags.mp hg
    have hs : R i (source e c) a := (Finset.mem_filter.mp (mem_flags.mp hh).1).2.2
    exact mem_flags.mpr ⟨Finset.mem_univ _,mem_flags.mpr ⟨second_triple hh,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.direct hi.le (h.sym i hi.le _ _ hs)⟩⟩⟩
  · rintro ⟨e,a,b⟩ he ⟨e',a',b'⟩ he' hf
    simp only [f,secondEdge,Prod.mk.injEq] at hf
    obtain ⟨hc,⟨⟨⟨ha,hq⟩,_,hp⟩,hb⟩,hx⟩ := hf
    exact Prod.ext (h.toSimple.edge_eq (mem_flags.mp he).1 (mem_flags.mp he').1 hx hq hp)
      (Prod.ext (Prod.ext ha hc) hb)

end SarnakK.SimLift
