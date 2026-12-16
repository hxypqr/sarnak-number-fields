module

public import SarnakK.SignBridgeLiftChoice
public import SarnakK.SignBridgeLiftChoose

/-!
# Single-stage simultaneous choice at the true arithmetic prices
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

variable {U V : Finset ↥S} {Z : ℕ → Finset ↥S}

set_option maxHeartbeats 1300000 in
theorem FrameSetup.choose
    (s : FrameSetup A (inside G ((Z 4).image Subtype.val)) D Q C₀)
    (h : Toll P.card (occupancy dK C₀ (D.cost 51)) (frameCount dK r D C₀)
      (shiftCost r (D.cost 0) (D.deg 0)) b dK σ t₀ t β C ε δ)
    (hs : S ⊆ I) (hX : ∀ x ∈ S, (marks x).card ≤ b)
    (hL : 0 < L) (hcap : (I.card:ℝ) ≤ L)
    (E : ↥S → ↥S → ℝ) (hdom : ∀ x y, labelKernel G projected S L P.card x y ≤ C + E x y)
    (hE : ∀ f : ↥S → ℝ, |1/L * ∑ x, f x * step (1/L) E f x| ≤ ε * (1/L * ∑ x, f x^2))
    (hr : LiftRegion (1/L) σ t₀ t β (onSet (labelKernel G projected S L P.card) (Z 4))
      U V Z) :
    ∃ H : Arcs I P, Symmetric H ∧
      ((inside G ((Z 4).image Subtype.val) \ H).card:ℝ) ≤ δ*L*(P.card:ℝ)^2 ∧
      ∃ c B, LiftChoice A (inside G ((Z 4).image Subtype.val)) H marks c B
        (D.cost 51) (D.deg 51) := by
  have hs' := induced_vertices (P := ↥P) G ((Z 4).image Subtype.val)
  rw [← kernel_induced] at hr
  rw [← Fintype.card_coe P] at h hr hdom
  have ht := s.frame.choose h s.colours (trimmed_size hX) hL hcap hs hs' hr E
    (fun x y => (kernel_mono projected S (Finset.filter_subset _ _) hL _ x y).trans
      (hdom x y)) hE
  obtain ⟨H,hH,hc,c,B,hB⟩ := ht
  refine ⟨H,hH.symmetric,?_,c,hB.choice (hs'.weaken (image_sub _))⟩
  rw [Fintype.card_coe] at hc
  convert hc using 1
  congr!

end SarnakK.SimLift
