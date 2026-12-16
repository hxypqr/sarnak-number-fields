module

public import SarnakK.SignBridgeLiftCover
public import SarnakK.MiddleWalks

/-!
# Incidence geometry of one lift at all comparison radii
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

abbrev Point (V P : Type) := V × P
abbrev Arrow (V P : Type) := Point V P × Point V P
abbrev Graph (V P : Type) := Finset (Arrow V P)

def flip (a : Arrow V P) : Arrow V P :=
  ((a.1.1,a.2.2),(a.2.1,a.1.2))

omit [Fintype V] [Fintype P] in
theorem flip_flip (a : Arrow V P) : flip (flip a) = a := rfl

def joinsPoint (G : Graph V P) (a b : Point V P) : Prop :=
  flip (a,b) ∈ G

/-- The target label p is fixed, while the source label q may vary. -/
def exceptional (G : Graph V P) (R : Point V P → Point V P → Prop)
    (y z : Point V P) : Finset P :=
  Finset.univ.filter fun p => ∃ x x' q,
    ((x,q),(y.1,p)) ∈ G ∧ ((x',q),(z.1,p)) ∈ G ∧ R (x,y.2) (x',z.2)

def nearColumn (L : Point V P → Point V P → Prop) (x : Point V P) (p : P) :=
  Finset.univ.filter fun y => L x (y,p)

structure Simple (G : Graph V P) : Prop where
  unique : ∀ a b d, (a,b) ∈ G → (a,d) ∈ G → b.2 = d.2 → b = d
  symmetric : ∀ a b, (a,b) ∈ G → (b,a) ∈ G

/-- A step from radius 4i to radius 4(i+1) uses two increases for
the cover, one for transport, and one for the common neighbour rule. -/
structure Frame (G : Graph V P) (χ : P → ℕ)
    (R : ℕ → Point V P → Point V P → Prop) (L : Point V P → Point V P → Prop)
    (W k J : ℕ) : Prop extends Simple G where
  pos : 0 < k
  refl : ∀ a, R 0 a a
  sym : ∀ i ≤ 51, ∀ a b, R i a b → R i b a
  mono : ∀ i j, i ≤ j → j ≤ 51 → ∀ a b, R i a b → R j a b
  edge : ∀ a b, joinsPoint G a b → R 0 a b
  common : ∀ i < 51, commonRule k (R i) (R (i+1))
  close : ∀ a b c d, R 51 a b → R 51 b c → R 51 c d → L a d
  transfer : ∀ x x' y y' p q c s,
    R 51 (x,p) (y,q) → R 51 (x',p) (y',q) → R 51 (x,c) (x',s) → L (y,c) (y',s)
  cap : ∀ a p, (nearColumn L a p).card ≤ W
  transit : ∀ i < 51, ∀ a b, ¬R (i+1) a b → (exceptional G (R i) a b).card ≤ k
  classes : ∀ a b : Point V P, χ a.2 ≠ χ b.2 →
    ∃ f : Point V P → Fin J, ∀ x y, joinsPoint G a x → joinsPoint G b x →
      joinsPoint G a y → joinsPoint G b y → f x = f y → R 0 x y

variable {G : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

theorem Frame.final (h : Frame G χ R L W k J) {i : ℕ} (hi : i ≤ 51)
    {a b : Point V P} (he : R i a b) : R 51 a b :=
  h.mono i 51 hi le_rfl a b he

theorem Frame.direct (h : Frame G χ R L W k J) {i : ℕ} (hi : i ≤ 51)
    {a b : Point V P} (he : R i a b) : L a b :=
  h.close a a b b (h.final (by decide) (h.refl _)) (h.final hi he)
    (h.final (by decide) (h.refl _))

theorem Frame.two (h : Frame G χ R L W k J) {i : ℕ} (hi : i ≤ 51)
    (a : Point V P) : (twoStep (R i) a).card ≤ Fintype.card P*W := by
  let U := Finset.univ.biUnion fun p => (nearColumn L a p).image fun y => (y,p)
  have hu : twoStep (R i) a ⊆ U := by
    intro b hb
    obtain ⟨_,z,hz,hb'⟩ := Finset.mem_filter.mp hb
    have hel := h.close a z b b (h.final hi hz) (h.final hi hb') (h.final (by decide) (h.refl _))
    exact Finset.mem_biUnion.mpr ⟨b.2,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨b.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hel⟩,rfl⟩⟩
  rw [← Finset.card_univ]
  exact (Finset.card_le_card hu).trans (Finset.card_biUnion_le_card_mul _ _ _
    fun p _ => Finset.card_image_le.trans (h.cap _ p))

end SarnakK.SimLift
