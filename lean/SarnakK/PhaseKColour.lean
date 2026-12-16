module

public import SarnakK.PhaseKLifts

/-!
# A single oriented comparison type on a dense network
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

open Overlap

/-- Quantitative price of retaining a single colour, including the passage
to a bipartite subgraph and the normalization for minimum degree. -/
theorem colour_price {D p k : ℕ} {C : ℝ} (hD : 1 ≤ D)
    (hc : 0 < C) (hx : 512*C ≤ D) (hk : 0 < k) (hk' : k ≤ D^p) :
    1 ≤ ((2*D:ℝ)^5)⁻¹/2/((8*k:ℕ):ℝ)/C * (D:ℝ)^(p+6) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hh : (k:ℝ) ≤ (D:ℝ)^p := by exact_mod_cast hk'
  have h := mul_le_mul hh hx (by positivity) (by positivity)
  push_cast
  field_simp
  rw [pow_add]
  nlinarith only [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ (D:ℝ)^5 by positivity)]

/- Keep the witnesses in the original orientation on the chosen bipartition.
No bound on the number of possible vertices enters the cost. -/
set_option maxHeartbeats 1000000 in
theorem select_colour {E : Arcs I P} {F : ↥I → 𝓞 K → ℂ} {h Q N D p : ℕ}
    {L X B C : ℝ} {clear : ↥I × ↥P → Prop}
    (hD : 1 ≤ D) (hc : 0 < C) (hx : 512*C ≤ D)
    (hr : Rich I P E F h Q N L X B C ((2*D:ℝ)^5)⁻¹)
    (hs : Selectable I P E F h Q N L X B C ((2*D:ℝ)^5)⁻¹ clear)
    {γ : Type} [Nonempty γ] (Y : Finset γ) (hy : Y.card ≤ D^p)
    (V : γ → (↥I × ↥P) × (↥I × ↥P) → Prop)
    (hv : ∀ a ∈ E, rationalBelow a.1.2.val ≠ rationalBelow a.2.2.val →
      clear a.1 → clear a.2 → ∃ y ∈ Y, V y a) :
    ∃ y ∈ Y, ∃ side : ↥I → Bool, ∃ G ⊆ E, ∃ S t,
      Network G S t ∧ 1 ≤ t*(D:ℝ)^(p+6) ∧
      ∀ a ∈ G, ((side a.1.1 = true ∧ side a.2.1 = false ∧ V y a) ∨
        (side a.2.1 = true ∧ side a.1.1 = false ∧ V y a.swap)) := by
  choose! col hcol hV using hv
  obtain ⟨y,hy',side,G,hG,_,⟨S,hn⟩,ha⟩ := hs Y col hcol
  refine ⟨y,hy',side,G,hG,S,_,hn,colour_price hD hc hx
    (Finset.card_pos.mpr ⟨y,hy'⟩) hy,?_⟩
  intro a h
  obtain ⟨hd,h₁,h₂,⟨hl,hr',he⟩|⟨hl,hr',he⟩⟩ := ha a h
  · exact .inl ⟨hl,hr',he ▸ hV a (hG h) hd h₁ h₂⟩
  · exact .inr ⟨hl,hr',he ▸ hV a.swap (hr.symmetric _ (hG h)) (Ne.symm hd) h₂ h₁⟩

end SarnakK.SimLift
