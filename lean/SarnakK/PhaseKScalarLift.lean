module

public import SarnakK.PhaseKColour
public import SarnakK.PhaseKScalarStage

/-!
# Simultaneous scalar lifting with a uniformly priced denominator
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open PrimeTransfer PrimeTransfer.ArchPeriod PrimeTransfer.MarkGraph Hecke Filter OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K



local notation "J" => Fin (Module.finrank ℚ K)
variable {I P : Finset (𝓞 K)}

def scalarRequest (s p : ℕ) : LiftRequest := ⟨0,s,0,p+6⟩

open Overlap
set_option maxHeartbeats 1500000 in
theorem scalar_lift {e : Coordinates K} {E : Arcs I P} {F : ↥I → 𝓞 K → ℂ}
    {h Q N D p B s : ℕ} {L X R C₀ : ℝ} {clear : ↥I × ↥P → Prop}
    {U : ↥I → MvPolynomial J ℝ} {cost : LiftBudget}
    (hh : 0 < h) (hD : 1 ≤ D) (hc : 0 < C₀) (hx : 512*C₀ ≤ D)
    (hr : Rich I P E F h Q N L X R C₀ ((2*D:ℝ)^5)⁻¹)
    (hs : Selectable I P E F h Q N L X R C₀ ((2*D:ℝ)^5)⁻¹ clear)
    (hu : ∀ i, (U i).totalDegree ≤ s)
    (hv : ∀ a ∈ E, rationalBelow a.1.2.val ≠ rationalBelow a.2.2.val →
      clear a.1 → clear a.2 → ∃ q, ScalarEdge e U (h:ℝ) s D p q a)
    (hl : LiftsOn e E X h D B (scalarRequest s p) cost) :
    ∃ G ⊆ E, ∃ (A : Stage e 0) (W : EdgeBook e 0 I P)
        (z : 𝓞 K → MvPolynomial J ℝ) (S : Finset (𝓞 K)) (q : ℕ),
      A.h = (h:ℝ) ∧ A.d = s ∧ 0 < q ∧ q ≤ D^p ∧
      (∀ x : ↥I, z x.val = MvPolynomial.C (q:ℝ)*U x) ∧
      Outcome A W G S z 1 ((D:ℝ)^p) ((X/h)^dK)
        (X^terminalPower K cost.modulus B s) (D^cost.loss) := by
  have hy : (Finset.Icc 1 (D^p)).card ≤ D^p := by simp [Nat.card_Icc]
  obtain ⟨q,hq,_,G,hG,S,t,hn,hd,ha⟩ :=
    select_colour hD hc hx hr hs _ hy (ScalarEdge e U (h:ℝ) s D p) (by
      intro a ha h₁ h₂ h₃
      obtain ⟨q,hq⟩ := hv a ha h₁ h₂ h₃
      exact ⟨q,Finset.mem_Icc.mpr ⟨hq.1,hq.2.1⟩,hq⟩)
  obtain ⟨hq₀,hq'⟩ := Finset.mem_Icc.mp hq
  have he : ∀ a ∈ G, ScalarEdge e U (h:ℝ) s D p q a := by
    intro a ha'
    rcases ha a ha' with ⟨_,_,h⟩|⟨_,_,h⟩
    · exact h
    · exact h.symm
  obtain ⟨A,W,z,hh',hs',h₀,hm,hz,hb⟩ := scalar_book (by exact_mod_cast hh) hD hu he
  refine ⟨G,hG,A,W,z,S,q,hh',hs',hq₀,hq',hz,?_⟩
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hbound : (D:ℝ)^p ≤ (D:ℝ)^(p+6) :=
    pow_le_pow_right₀ hD' (Nat.le_add_right ..)
  have hh₀ : A.law.scale ≤ (D:ℝ)^(p+6) := h₀.le.trans (by positivity)
  simpa only [scalarRequest,pow_zero] using
    hl hG hn hd hh' hs' hh₀ (z:=z) (by simpa only [scalarRequest,pow_zero] using hm) hb hbound

end SarnakK.SimLift
