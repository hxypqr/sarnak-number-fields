module

public import SarnakK.SignBridgeLiftFrame

/-!
# Exact matching by the two edge labels
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

omit [Fintype V] [Fintype P] in
section

def source (e : Arrow V P) (c : P) : Point V P := (e.1.1,c)
def target (e : Arrow V P) (c : P) : Point V P := (e.2.1,c)

def accepts (G : Graph V P) (e : Arrow V P) (a : Point V P) : Prop :=
  ∃ y, ((a.1,e.1.2),(y,e.2.2)) ∈ G

def send (G : Graph V P) (e : Arrow V P) (a : Point V P) : Point V P :=
  (if h : accepts G e a then h.choose else a.1,a.2)

def matching (G : Graph V P) (e : Arrow V P) (a b : Point V P) : Prop :=
  a.2 = b.2 ∧ ((a.1,e.1.2),(b.1,e.2.2)) ∈ G

theorem accepts.sent {e : Arrow V P} {a : Point V P} (h : accepts G e a) :
    matching G e a (send G e a) := by
  refine ⟨rfl,?_⟩
  simpa only [send,dite_eq_left h] using h.choose_spec

theorem accepts.start {e : Arrow V P} (he : e ∈ G) (c : P) :
    accepts G e (source e c) := ⟨_,he⟩

theorem Simple.incoming (h : Simple G) {x y z : Point V P}
    (hx : (x,z) ∈ G) (hy : (y,z) ∈ G) (hxy : x.2 = y.2) : x = y :=
  h.unique z x y (h.symmetric _ _ hx) (h.symmetric _ _ hy) hxy

theorem Simple.send_start (h : Simple G) {e : Arrow V P} (he : e ∈ G) (c : P) :
    send G e (source e c) = target e c :=
  by
    have hu := h.unique e.1 ((send G e (source e c)).1,e.2.2)
      e.2 (accepts.start he c).sent.2 he rfl
    have h₁ := congrArg Prod.fst hu
    exact Prod.ext h₁ rfl

theorem Simple.send_injective (h : Simple G) {e : Arrow V P} {a b : Point V P}
    (ha : accepts G e a) (hb : accepts G e b) (he : send G e a = send G e b) : a = b := by
  have ha' := ha.sent.2
  rw [he] at ha'
  have h₁ := congrArg Prod.fst (h.incoming ha' hb.sent.2 rfl)
  have h₂ := congrArg Prod.snd he
  exact Prod.ext h₁ h₂

theorem Simple.edge_eq (h : Simple G) {e f : Arrow V P} (he : e ∈ G) (hf : f ∈ G)
    (hs : e.1.1 = f.1.1) (hq : e.1.2 = f.1.2) (hp : e.2.2 = f.2.2) : e = f := by
  have h₁ := Prod.ext hs hq
  have hx : (e.1,e.2) ∈ G := he
  rw [h₁] at hx
  exact Prod.ext h₁ (h.unique _ _ _ hx hf hp)

theorem Simple.edge_eq_of_marks (h : Simple G) {e f : Arrow V P} (he : e ∈ G) (hf : f ∈ G)
    (ht : e.2.1 = f.2.1) (hq : e.1.2 = f.1.2) (hp : e.2.2 = f.2.2) : e = f := by
  have h₂ := Prod.ext ht hp
  have hx : (e.1,e.2) ∈ G := he
  rw [h₂] at hx
  exact Prod.ext (h.incoming hx hf hq) h₂

theorem send_eq_of_labels (G : Graph V P) {e f : Arrow V P}
    (hq : e.1.2 = f.1.2) (hp : e.2.2 = f.2.2) : send G e = send G f := by
  rcases e with ⟨⟨x,q⟩,y,p⟩
  rcases f with ⟨⟨x',q'⟩,y',p'⟩
  change q = q' at hq
  change p = p' at hp
  subst q'; subst p'
  rfl

theorem accepts_eq_of_labels (G : Graph V P) {e f : Arrow V P}
    (hq : e.1.2 = f.1.2) (hp : e.2.2 = f.2.2) : accepts G e = accepts G f := by
  funext a
  simp only [accepts,hq,hp]

end

theorem Frame.domino (h : Frame G χ R L W k J) {i : ℕ} (hi : i ≤ 51)
    {e : Arrow V P} (he : e ∈ G) {a : Point V P} (ha : accepts G e a)
    {c : P} (hr : R i (source e c) a) : L (target e c) (send G e a) :=
  h.transfer _ _ _ _ e.2.2 e.1.2 _ _
    (h.final (by decide) (h.edge _ _ he)) (h.final (by decide) (h.edge _ _ ha.sent.2))
    (h.final hi hr)

end SarnakK.SimLift
