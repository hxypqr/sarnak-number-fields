module

public import SarnakK.ComponentOrbit
public import SarnakK.QuotientExpansion

/-!
# From terminal edge comparisons to a bound on the maximal order

The analytic assumptions concern spectral data on the original graph
and bounds for individual character twists. The choice of quotient,
the compatible labelling, the component, the restricted edge cover
and the saving from the quotient order are derived here.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open MeasureTheory SarnakK.Overlap SarnakK.ColourMatrix SarnakK.OrbitOrders
open scoped Classical NumberField BigOperators

variable {Ω J V R : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
    {Y N C W e t : ℝ} {U : Finset V} {E F : Finset ((↥U × R) × (↥U × R))}

def restrictEdges (D : EdgeData μ J E Y N C W e) (hF : F ⊆ E) :
    EdgeData μ J F Y N C W e where
  embed := D.embed
  z := D.z
  χ := D.χ
  w := D.w
  b := D.b
  main := D.main
  meas := D.meas
  unit := D.unit
  nonneg := D.nonneg
  upper := D.upper
  prime := D.prime
  pairInt := D.pairInt
  densityInt := D.densityInt
  mainInt := D.mainInt
  smoothInt := D.smoothInt
  totalMain := D.totalMain
  totalSmooth := D.totalSmooth
  separated := D.separated
  pairPos := D.pairPos
  cover := fun x y p q h => D.cover x y p q (hF h)

variable {K ι : Type} [Field K] [NumberField K] {I P B : Finset (𝓞 K)}
    {G : Finset ((↥I × ↥P) × (↥I × ↥P))} [Fintype ι] [DecidableEq ι]
    {A : 𝓞 K → Matrix ι ι ℤ} {d b : ℕ}

theorem terminal_expansion (hA : ColourMatrix A d) (hd : 0 < d) (hpoly : PolynomialEntries A)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hcard : ∀ x, (primeRow G B x).card = (outgoing G (fun a => a.1.val) B x).card)
    (hrow : ∀ x ∈ B, ∀ f ∈ primeRow G B x, f.1 ∈ P ∧ f.2 ∈ P ∧
      rationalBelow f.1 ≠ rationalBelow f.2 ∧ primeGo G B x f ∈ B)
    {o : 𝓞 K} (hb : 0 < b) (hc : ComponentDegree P B (primeRow G B) (primeGo G B) b o)
    (u : 𝓞 K → ι → ℝ)
    (hord : ∀ y ∈ orderComponent B (primeRow G B) (primeGo G B) b o,
      addOrderOf (residue (u y)) = b)
    (hedge : ∀ x ∈ B, ∀ f ∈ primeRow G B x, ∃ z,
      applyReal (A f.1) (u x) - applyReal (A f.2) (u (primeGo G B x f)) = column z)
    (hdeg : ∀ x ∈ B, t * (P.card : ℝ) ^ 2 / 2 ≤ ((primeRow G B x).card : ℝ))
    (hcost : 2 * (Module.finrank ℚ K : ℝ) * b.primeFactors.card * P.card ≤ t * (P.card : ℝ) ^ 2 / 4)
    (hsub : B ⊆ I) (hY : 0 < Y) (hN : 0 < (P.card : ℝ)) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hsmall : 2 * ((1 / Y) * (2 * e ^ 2) * W) ≤ t / 4)
    (D : EdgeData μ J G Y P.card C W e)
    (hinput : ∀ H : Subgroup (labelRing K b)ˣ, ∃ g : J → (labelRing K b)ˣ ⧸ H,
      (∀ p : ↥P, g (D.embed p) = QuotientGroup.mk' H (labelUnit b p.val)) ∧
      ∀ a : ↥I → (labelRing K b)ˣ ⧸ H, TwistInput D a g) :
    (b : ℝ) * (t / 4) ^ 2 ≤ (loss d : ℝ) * (2 * (C * ((1 / Y) * B.card))) ^ 2 := by
  obtain ⟨S,hS,hne,hmin,H,hH,ξ,hξ⟩ :=
    component_orbit hA hd hpoly hp hcard hrow hb hc u hord hedge hdeg hcost
  obtain ⟨g,hg,hg'⟩ := hinput H
  have : Finite (labelRing K b)ˣ := residue_units_finite K hb
  let : Fintype ((labelRing K b)ˣ ⧸ H) := Fintype.ofFinite _
  have hF : componentEdges G b S ⊆ G := by
    intro f hf
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
  have hT : TwistData (restrictEdges D hF) ξ g := by
    refine ⟨?_,?_⟩
    · exact ⟨(hg' ξ).prime,(hg' ξ).pairInt,(hg' ξ).densityInt,(hg' ξ).separated⟩
    · intro x y p q hxy
      change g (D.embed q) * ξ x = g (D.embed p) * ξ y
      rw [hg,hg]
      exact hξ x y p q hxy
  have h := order_of_expansion _ _ _ hT hY hN (Finset.Subset.trans hS hsub) hne
    (by positivity : 0 ≤ t / 4) hsmall hmin hH
  refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hS)) (by positivity)) hC)
    (by norm_num)

end SarnakK.Frequency
