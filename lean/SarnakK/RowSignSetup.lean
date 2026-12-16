module

public import SarnakK.RowSignLadder
public import SarnakK.RowSignFibres
public import SarnakK.RowSignChoice
public import SarnakK.SignBridgeLiftFrame

/-!
# A single ladder for every comparison used by the combinatorial frame
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open RobustSet
variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {I P : Finset (𝓞 K)} {Q C T : ℝ} {k r : ℕ}
    {A : Stage e r} {G : Arcs I P} {D : Ladder A.law.scale T k}
local notation "dK" => Module.finrank ℚ K

def radiusAt (A : Stage e r) (D : Ladder A.law.scale T k) (i : ℕ)
    (x y : ↥I × ↥P) : Prop :=
  Related A x.1.val x.2.val y.1.val y.2.val (D.cost i) (D.deg i)

def frameCount (d r : ℕ) {B T : ℝ} {k : ℕ} (D : Ladder B T k) (C : ℝ) :=
  shiftCost r (D.cost 51) (D.deg 51) * d * occupancy d C (D.cost 51) + 1

structure FrameSetup (A : Stage e r) (G : Arcs I P) (D : Ladder A.law.scale T k)
    (Q C : ℝ) : Prop where
  band : Band e P Q C
  inj : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P
  sep : ∃ h : ℕ, A.h = (h:ℝ) ∧ SeparatedCentres I h
  one : 1 ≤ T
  simple : Simple G
  graph : OnGraph A G T k
  room : ∀ p ∈ P, ∀ q ∈ P, ∀ a ∈ P, A.Room (p*q*a) (D.cost 51) (D.deg 51)

namespace FrameSetup
variable (s : FrameSetup A G D Q C)
include s

theorem floor (i : ℕ) : 1 ≤ D.cost i :=
  s.one.trans (D.floor A.law.pos s.one i)

theorem mono {i j : ℕ} (h : i ≤ j) {x y : ↥I × ↥P} (hr : radiusAt A D i x y) :
    radiusAt A D j x y :=
  Related.mono hr (D.mono A.law.pos s.one h) (D.degree_mono h)

theorem edge {a b : ↥I × ↥P} (h : joinsPoint G a b) (i : ℕ) : radiusAt A D i a b :=
  (s.graph (flip (a,b)) h).mono (D.floor A.law.pos s.one i) (D.degree_lower _)

theorem direct {a b : ↥I × ↥P} {i : ℕ} (hi : i ≤ 51) (h : radiusAt A D i a b) :
    Close e C Q A.h (D.cost 51) a b := by
  have hh := s.mono hi h
  exact s.band.triple (x := a) (y := b) (z := b) (w := b) hh
    (Related.refl A b.1.val b.2.val (s.floor 51) _) (Related.refl A b.1.val b.2.val (s.floor 51) _)

theorem cap (a : ↥I × ↥P) (p : ↥P) :
    (nearColumn (Close e C Q A.h (D.cost 51)) a p).card ≤ occupancy dK C (D.cost 51) := by
  obtain ⟨h,he,hs⟩ := s.sep
  have hh : 0 < h := Nat.cast_pos.mp (he ▸ A.pos : 0 < (h:ℝ))
  rw [he]
  exact s.band.occupancy hh hs a p _

theorem roomAt {i : ℕ} (hi : i ≤ 51) (p q a : ↥P) :
    A.Room (p.val*q.val*a.val) (D.cost i) (D.deg i) :=
  (s.room p.val p.property q.val q.property a.val a.property).mono
    (s.floor i) (D.mono A.law.pos s.one hi) (D.degree_mono hi)

theorem roomMerge {i : ℕ} (hi : i < 51) (p q a : ↥P) :
    A.Room (p.val*q.val*a.val)
      (mergePrice A.law.scale (D.cost i) (D.deg i)) (D.deg i+D.deg i) := by
  have h := s.roomAt (i := i+1) hi p q a
  rw [D.advance,D.next] at h
  exact h.mono ((s.floor i).trans (mergePrice_ge A.law.pos (s.floor i) _))
    (transitPrice_ge A.law.pos (s.floor i) _) (Nat.le_add_right _ _)

end FrameSetup

end SarnakK.SimLift
