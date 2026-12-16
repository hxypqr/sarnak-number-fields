module

public import SarnakK.RowSignFrameSteps

/-!
# Realization of the full combinatorial frame at all radii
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

namespace FrameSetup
variable (s : FrameSetup A G D Q C)
include s

theorem classes (a b : ↥I × ↥P) (h : primeColour a.2 ≠ primeColour b.2) :
    ∃ f : (↥I × ↥P) → Fin (shiftCost r (D.cost 0) (D.deg 0)), ∀ x y,
      joinsPoint G a x → joinsPoint G b x → joinsPoint G a y → joinsPoint G b y →
      f x = f y → radiusAt A D 0 x y := by
  let active (x : ↥I × ↥P) := joinsPoint G a x ∧ joinsPoint G b x
  have hR (x : Subtype active) :
      A.Room (x.val.2.val*a.2.val*b.2.val) (mergePrice A.law.scale T k) (k+k) := by
    have h₁ := s.roomAt (i := 0) (by decide) x.val.2 a.2 b.2
    rwa [D.initial,D.start] at h₁
  have hab (x : Subtype active) :
      Related A a.1.val a.2.val x.val.1.val x.val.2.val T k ∧
      Related A b.1.val b.2.val x.val.1.val x.val.2.val T k :=
    ⟨s.graph (flip (a,x.val)) x.property.1,s.graph (flip (b,x.val)) x.property.2⟩
  obtain ⟨f,hf⟩ := middle_classes (fun x : Subtype active => x.val.1.val)
    (fun x => x.val.2.val) (fun x => s.band.ne x.val.2.property)
    (s.band.prime _ a.2.property) (s.band.prime _ b.2.property) h hab hR
  unfold radiusAt
  rw [D.initial,D.start]
  refine ⟨fun x => if hx : active x then f ⟨x,hx⟩ else ⟨0,shiftCost_one _ _ _⟩,?_⟩
  intro x y h₁ h₂ h₃ h₄ he
  have hx : active x := ⟨h₁,h₂⟩
  have hy : active y := ⟨h₃,h₄⟩
  exact hf ⟨x,hx⟩ ⟨y,hy⟩ (by simpa only [dite_eq_left hx,dite_eq_left hy] using he)

theorem frame :
    Frame G primeColour (radiusAt A D) (Close e C Q A.h (D.cost 51))
      (occupancy dK C (D.cost 51)) (frameCount dK r D C)
      (shiftCost r (D.cost 0) (D.deg 0)) := by
  refine ⟨s.simple,Nat.succ_pos _,?_,?_,?_,?_,?_,?_,?_,s.cap,fun _ hi => s.transit hi,s.classes⟩
  · intro a
    exact Related.refl A a.1.val a.2.val (s.floor 0) _
  · intro i _ a b h
    exact Related.symm h
  · exact fun _ _ h _ _ _ hr => s.mono h hr
  · exact fun _ _ h => s.edge h _
  · exact fun _ hi => s.common hi
  · intro a b c d h h' h''
    exact s.band.triple (x := a) (y := b) (z := c) (w := d) h h' h''
  intro x x' y y' p q c t h h' h''
  exact s.band.square (x := x) (x' := x') (y := y) (y' := y')
    (p := p) (q := q) (c := c) (s := t) h h' h''

end FrameSetup

end SarnakK.SimLift
