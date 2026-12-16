module

public import SarnakK.SignBridgeLiftPicked
public import SarnakK.SignBridgeLiftProjected
public import SarnakK.RowSignFrame
public import SarnakK.RowSignRound

/-!
# From finite labelled clusters to the polynomial lift choice
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open NumberField Overlap RobustSet Frequency MeasureTheory

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {I P S : Finset (𝓞 K)} {G H G₀ : Arcs I P}
    {k r b : ℕ} {A : Stage e r} {Q C₀ T : ℝ} {D : Ladder A.law.scale T k}
    {σ t₀ t β L ε δ C : ℝ} {marks : 𝓞 K → Finset ℕ}

def trimmed (S : Finset (𝓞 K)) (marks : 𝓞 K → Finset ℕ) (x : ↥I) :=
  if x.val ∈ S then marks x.val else ∅

omit [NumberField K] in
theorem trimmed_size (hm : ∀ x ∈ S, (marks x).card ≤ b) (x : ↥I) :
    (trimmed S marks x).card ≤ b := by
  unfold trimmed
  split
  · exact hm _ ‹_›
  simp

theorem FrameSetup.colours (s : FrameSetup A G D Q C₀) :
    colourCap (primeColour (P := P)) dK Finset.univ := by
  have hc : colourCap (fun x : ↥P => x.val) 1 Finset.univ := by
    intro x
    apply Finset.card_le_one.mpr
    intro i hi j hj
    simp only [Finset.mem_filter] at hi hj
    exact Subtype.ext (hi.2.trans hj.2.symm)
  change colourCap (fun a : ↥P => rationalBelow a.val) dK Finset.univ
  simpa only [mul_one] using
    prime_colourCap _ P (fun x _ => x.property) hc s.band.prime s.inj

set_option maxHeartbeats 600000 in
theorem Picked.choice {c : ↥P} {B : ↥I → Finset (↥I × ↥P)}
    (h : Picked G H primeColour (trimmed S marks) (radiusAt A D 51) c B)
    (hg : OnVertices G S) :
    ∃ B', LiftChoice A G H marks c B' (D.cost 51) (D.deg 51) := by
  let F := fun x : 𝓞 K => if hx : x ∈ I ∧ x ∈ S then B ⟨x,hx.1⟩ else ∅
  refine ⟨F,h.sub,?_,?_,?_⟩
  · intro x i hi
    unfold F at hi
    split at hi
    · rename_i hx
      obtain ⟨hi,hj,hr⟩ := h.member ⟨x,hx.1⟩ i hi
      simp only [trimmed,ite_eq_left hx.2] at hj
      exact ⟨hi,hj,hr⟩
    simp at hi
  · intro x i hi j hj
    unfold F at hi hj
    split at hi
    · rename_i hx
      rw [dite_eq_left hx] at hj
      exact h.cluster _ _ hi _ hj
    simp at hi
  intro g he
  obtain ⟨hx,hy⟩ := hg g (h.sub he)
  obtain ⟨ha,i,hi,j,hj,hm⟩ := h.transport g he
  change g.1.1.val ∈ S at hx
  change g.2.1.val ∈ S at hy
  simp only [trimmed,ite_eq_left hx] at ha
  refine ⟨ha,i,?_,j,?_,hm⟩
  · simpa only [F,dite_eq_left (And.intro g.1.1.property hx)] using hi
  simpa only [F,dite_eq_left (And.intro g.2.1.property hy)] using hj

end SarnakK.SimLift
