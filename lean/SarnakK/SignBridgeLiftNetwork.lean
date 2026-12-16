module

public import SarnakK.SignBridgeLiftRows
public import SarnakK.SignBridgeLiftSurvive

/-!
# The surviving fourth layer is a nonempty network with uniform degree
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

set_option maxHeartbeats 600000 in
omit [NumberField K] in
theorem Network.surviving {t₀ d β : ℝ} (h : Network G S t) (hL : 0 < L)
    (hN : 0 < (P.card:ℝ)) (ht : 0 < t₀) (hd : 0 < d)
    (hsub : H ⊆ G) (hs : ∀ a b, (a,b) ∈ H → (b,a) ∈ H)
    {U V : Finset ↥S} {Z : ℕ → Finset ↥S}
    (hr : LiftRegion (1/L) σ (t₀/2) (d/2) β
      (onSet (labelKernel H (fun a => a.1.val) S L P.card) (Z 4)) U V Z) :
    Network (I := I) (P := P) H ((Z 4).image Subtype.val) d := by
  refine ⟨h.prime,h.injective,?_,hs,?_,?_,region_nonempty S (half_pos ht) hr,hd,?_⟩
  · intro a b c hab hac hbc
    exact h.unique a b c (hsub hab) (hsub hac) hbc
  · intro a b hab
    exact h.distinct a b (hsub hab)
  · intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact h.subset x.property
  · intro x hx
    rw [← div_mul_eq_mul_div]
    exact region_degree _ S H hL hN hr x hx

omit [NumberField K] in
theorem Network.kernel_rows (h : Network G S t) (hL : 0 < L) (hN : 0 < (P.card:ℝ)) :
    ∀ x, 1/L * ∑ y, labelKernel G (fun a => a.1.val) S L P.card x y ≤ 1 := by
  intro x
  rw [labelKernel_row _ _ _ hL,div_le_iff₀ (by positivity),one_mul]
  exact h.max_degree _ x.property

end SarnakK.SimLift
