module

public import SarnakK.SignBridgeLiftNetwork

/-!
# One peeling rule for all subsequent graphs of an adaptive lifting process
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open NumberField Overlap RobustSet Frequency MeasureTheory

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {I P S : Finset (𝓞 K)} {G H : Arcs I P} {L Y C W η σ t : ℝ}
    {Ω J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}

set_option maxHeartbeats 1800000 in
omit [NumberField K] in
theorem Network.adaptive_region {t₀ d β b e ε : ℝ} (h : Network G S t)
    (hL : 0 < L) (hN : 0 < (P.card:ℝ)) (hd : 0 < d) (ht : d ≤ t₀)
    (hc : 0 < C) (he : 0 ≤ e)
    (hε : 8 * ε ≤ d) (hb : 8 * C * b ≤ d)
    (hgap : 4 * e + d * (1/L) ≤ d * b)
    (hsize : 4 * e ≤ d * (t₀/2)) (hsmall : 16 * (e + 2*(4*e/d)) ≤ β)
    (E : ↥S → ↥S → ℝ)
    (hdom : ∀ x y, labelKernel G (fun a => a.1.val) S L P.card x y ≤ C + E x y)
    (hE : ∀ f : ↥S → ℝ, |1/L * ∑ x, f x * step (1/L) E f x| ≤ ε * (1/L * ∑ x, f x ^ 2))
    {U V : Finset ↥S} {Z : ℕ → Finset ↥S}
    (hreg : LiftRegion (1/L) σ t₀ d (3/4 * β)
      (onSet (labelKernel G (fun a => a.1.val) S L P.card) (Z 4)) U V Z) :
    ∃ R : Arcs I P → Finset ↥S, (∀ H, R H ⊆ Z 4) ∧ (∀ H H', H' ⊆ H → R H ⊆ R H') ∧
      ∀ H ⊆ G, (∀ a b, (a,b) ∈ H → (b,a) ∈ H) →
      ((G \ H).card:ℝ) ≤ e*L*(P.card:ℝ)^2 →
      d * mass (1/L) (R H) ≤ 4*e ∧
      LiftRegion (1/L) σ (t₀/2) (d/2) (β/2)
        (onSet (labelKernel H (fun a => a.1.val) S L P.card) (Z 4 \ R H))
        (U \ R H) (V \ R H) (fun i => Z i \ R H) ∧
      Network (I := I) (P := P) H ((Z 4 \ R H).image Subtype.val) d := by
  let z (a : ↥I × ↥P) := a.1.val
  let R (H : Arcs I P) := removed z S G H L P.card d (Z 4)
  refine ⟨R,fun H => forced_subset _ _ _ _ _,fun H H' h => removed_antitone z S G h hL _ _ _,?_⟩
  intro H hsub hsym hcost
  have hl : ((G \ H).card:ℝ) ≤ e*L*(P.card:ℝ)^2 := hcost
  obtain ⟨hm,hr⟩ := retained_region z S hsub hL hN hd ht hc he hε hb hgap hsize hsmall
    h.symmetric (h.kernel_rows hL hN) (by
      convert hl using 1; congr 4; exact Subsingleton.elim _ _) E hdom hE hreg
  refine ⟨hm,hr,?_⟩
  exact h.surviving hL hN (hd.trans_le ht) hd hsub hsym (Z := fun i => Z i \ R H) hr

end SarnakK.SimLift
