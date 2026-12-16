module

public import SarnakK.RowSignSetup

/-!
# Common-neighbour and transport bounds throughout the radius ladder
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

set_option maxHeartbeats 1600000 in
theorem common {i : ℕ} (hi : i < 51) :
    commonRule (frameCount dK r D C) (radiusAt A D i (I := I) (P := P))
      (radiusAt A D (i+1)) := by
  intro x y S hs hh
  let m := D.deg i+D.deg i
  let U := mergePrice A.law.scale (D.cost i) (D.deg i)
  have hl : U ≤ D.cost (i+1) := by
    rw [D.advance]
    exact transitPrice_ge A.law.pos (s.floor i) _
  have hk : m ≤ D.deg (i+1) := by rw [D.next]; exact Nat.le_add_right _ _
  have h₁ : 1 ≤ U := (s.floor i).trans (mergePrice_ge A.law.pos (s.floor i) _)
  have hcount := s.band.column_count s.inj S
    (nearColumn (Close e C Q A.h (D.cost 51)) x)
    (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.direct hi.le (hh z hz).1⟩)
    (s.cap x)
  have hc : shiftCost r U m < (Finset.univ.image fun z : ↥S =>
      rationalBelow z.val.2.val).card := by
    refine lt_of_le_of_lt (shiftCost_mono r h₁
      (hl.trans (D.mono A.law.pos s.one (show i+1 ≤ 51 from hi)))
      (hk.trans (D.degree_mono (show i+1 ≤ 51 from hi)))) ?_
    by_contra! h
    exact (Nat.not_succ_le_self _) (hs.trans
      (hcount.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))))
  exact (common_neighbours (fun z : ↥S => z.val.1.val) (fun z => z.val.2.val)
    (fun z => s.band.prime _ z.val.2.property) (s.band.ne y.2.property)
    (fun z => hh z.val z.property) (fun z w => s.roomMerge hi y.2 z.val.2 w.val.2) hc).mono hl hk

set_option maxHeartbeats 1500000 in
theorem transit {i : ℕ} (hi : i < 51) (a b : ↥I × ↥P)
    (hn : ¬radiusAt A D (i+1) a b) :
    (exceptional G (radiusAt A D i) a b).card ≤ frameCount dK r D C := by
  let S := exceptional G (radiusAt A D i) a b
  have hm (p : ↥S) : ∃ x x' q,
      ((x,q),(a.1,p.val)) ∈ G ∧ ((x',q),(b.1,p.val)) ∈ G ∧
      radiusAt A D i (x,a.2) (x',b.2) := by
    have hp := p.property
    unfold S exceptional at hp
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hp
    exact hp
  choose x y q hx hy hh using hm
  have h₁ (p : ↥S) : Related A (x p).val p.val.val a.1.val (q p).val (D.cost i) (D.deg i) :=
    (s.graph _ (hx p)).mono (D.floor A.law.pos s.one i) (D.degree_lower i)
  have h₂ (p : ↥S) : Related A (y p).val p.val.val b.1.val (q p).val (D.cost i) (D.deg i) :=
    (s.graph _ (hy p)).mono (D.floor A.law.pos s.one i) (D.degree_lower i)
  have hc : (Finset.univ.image fun p : ↥S => rationalBelow p.val.val).card ≤
      shiftCost r (D.cost (i+1)) (D.deg (i+1)) := by
    by_contra! h
    apply hn
    unfold radiusAt
    rw [D.advance,D.next] at h ⊢
    exact transport_neighbours (fun p : ↥S => (x p).val) (fun p => (y p).val)
      (fun p => p.val.val) (fun p => (q p).val)
      (fun p => s.band.prime _ p.val.property) (s.band.ne b.2.property)
      (fun p => ⟨h₁ p,h₂ p,hh p⟩)
      (fun p p' => by
        have h' := s.roomAt (i := i+1) hi b.2 p.val p'.val
        rwa [D.advance,D.next] at h') h
  have hmax := shiftCost_mono r (s.floor (i+1))
    (D.mono A.law.pos s.one (show i+1 ≤ 51 from hi)) (D.degree_mono (show i+1 ≤ 51 from hi))
  refine (s.band.label_count s.inj S).trans
    ((Nat.mul_le_mul_right dK (hc.trans hmax)).trans ?_)
  have hw : 1 ≤ occupancy dK C (D.cost 51) :=
    Nat.succ_le_of_lt (by unfold occupancy; positivity)
  exact le_trans (Nat.le_mul_of_pos_right _ hw) (Nat.le_succ _)

end FrameSetup

end SarnakK.SimLift
