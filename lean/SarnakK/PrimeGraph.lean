module

public import SarnakK.OverlapExtract
public import SarnakK.OverlapPrune
public import SarnakK.PrimeFibre
public import SarnakK.SeparatedTests

/-!
# A graph on integral centres with two prime labels per edge

Here v (i,q) x is the test at the multiple q * m(x), including any
column weight. The geometric and arithmetic hypotheses are kept apart.
The input about the mark is a total error bound on actual overlaps.
No cancellation of the unmarked overlaps is required.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical NumberField BigOperators

variable {K : Type} [Field K] [NumberField K] {A P : Finset (𝓞 K)}
    {X : Type} [Fintype X] (v : ↥A × ↥P → X → ℂ)

def primeEdges (τ : ℝ) :=
  graph v (fun a => rationalBelow a.2.val) τ

omit [NumberField K] in
theorem primeEdges_symmetric {τ : ℝ} {a b : ↥A × ↥P}
    (he : (a,b) ∈ primeEdges v τ) : (b,a) ∈ primeEdges v τ :=
  symmetric v (fun c => rationalBelow c.2.val) he

/-- An edge from (i,q) to (k,p) yields the manuscript's order
(i,k,p,q). Its two labels also have different rational primes below. -/
theorem primeEdges_geometry (m : X → 𝓞 K) {Q h τ : ℝ}
    (hp : ∀ q ∈ P, ∀ φ : K →+* ℂ, ‖φ (q : K)‖ ≤ Q)
    (hz : ∀ i ∈ A, ∀ φ : K →+* ℂ, 2 * Q * h < ‖φ (i : K)‖)
    (hs : ∀ a x, v a x ≠ 0 → ∀ φ : K →+* ℂ,
      ‖φ ((a.2.val * m x : 𝓞 K) : K) - φ (a.1.val : K)‖ ≤ h)
    {i k : ↥A} {p q : ↥P} (he : ((i,q),(k,p)) ∈ primeEdges v τ) :
    i.val ≠ k.val ∧ q.val ≠ p.val ∧ rationalBelow q.val ≠ rationalBelow p.val ∧
      τ ≤ ‖plain v ((i,q),(k,p))‖ ∧ ∀ φ : K →+* ℂ,
      ‖φ ((p.val * i.val : 𝓞 K) : K) - φ ((q.val * k.val : 𝓞 K) : K)‖ ≤ 2 * Q * h := by
  have hed := (graph_spec (v := v) (lab := fun a => rationalBelow a.2.val)
    (τ := τ) (e := ((i,q),(k,p)))).mp he
  have hne : rationalBelow q.val ≠ rationalBelow p.val := hed.2.1
  have he' : ((i,q),(k,p)) ∈ graph v (fun a => a.2.val) τ :=
    graph_spec.mpr ⟨hed.1, fun hqp => hne (congrArg rationalBelow hqp), hed.2.2⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := edge_geometry v (fun a => a.2.val) (fun a => a.1.val) m
    (fun a => hp _ a.2.property) (fun a => hz _ a.1.property) hs he'
  exact ⟨h₁,h₂,hne,h₃,h₄⟩

/-- A quantitative criterion for a nonempty set of centres with
minimum labelled outdegree d. The second term in the budget is the
full cost of discarding pairs over the same rational prime. -/
theorem prime_core (m : X → 𝓞 K) {Q h r : ℝ} {H : ℕ}
    (hr : 0 < r) (hgap : 4 * Q * h < r * H) (hsep : SeparatedCentres A H)
    (hprime : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hinj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P)
    (hp : ∀ q ∈ P, ∀ φ : K →+* ℂ, ‖φ (q : K)‖ ≤ Q)
    (hl : ∀ q ∈ P, ∀ φ : K →+* ℂ, r ≤ ‖φ (q : K)‖)
    (hs : ∀ a x, v a x ≠ 0 → ∀ φ : K →+* ℂ,
      ‖φ ((a.2.val * m x : 𝓞 K) : K) - φ (a.1.val : K)‖ ≤ h)
    (ν : X → ℝ) (u : X → ℂ) (hν : ∀ x, 0 ≤ ν x) (hu : ∀ x, ‖u x‖ ≤ 1)
    {τ M ρ E d : ℝ} (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hbound : ∀ e ∈ active v, ‖plain v e‖ ≤ M)
    (hρ : 0 ≤ ρ) (hrow : ∀ i, ρ ≤ ‖∑ x, (ν x : ℂ) * u x * (∑ q, v (i,q) x)‖)
    (herr : (∑ e ∈ active v, ‖weighted v ν e - plain v e‖) ≤ E)
    (hd : 0 ≤ d)
    (hbudget : (∑ x, ν x) * (E + ((A.card : ℝ) * P.card * Module.finrank ℚ K) * M +
      ((A.card : ℝ) * P.card * P.card) * τ + (2 * d * A.card) * M) < ((A.card : ℝ) * ρ) ^ 2) :
    2 * d * A.card < ((primeEdges v τ).card : ℝ) ∧
    ∃ S ⊆ A, S.Nonempty ∧
      ∀ i ∈ S, d ≤ ((outgoing (primeEdges v τ) (fun a => a.1.val) S i).card : ℝ) := by
  let p : ↥A × ↥P → 𝓞 K := fun a => a.2.val
  let z : ↥A × ↥P → 𝓞 K := fun a => a.1.val
  have ht : UniqueTargets v p := by
    refine unique_of_spacing p z m hr hgap (fun a => hp _ a.2.property)
      (fun a => hl _ a.2.property) ?_ ?_ hs
    · exact fun a b he hf => Prod.ext (Subtype.ext hf) (Subtype.ext he)
    · exact fun b c => hsep _ b.1.property _ c.1.property
  have hm : 2 * d * A.card < ((graph v (rationalBelow ∘ p) τ).card : ℝ) := by
    refine many_edges ht (P := P) (fun a => a.2.property) rationalBelow
      (D := Module.finrank ℚ K) (fun _ hq => rational_fibre_bound P hprime hinj hq)
      ν u hν hu hτ hM hbound hρ hrow herr ?_
    simpa only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul] using hbudget
  obtain ⟨S,hS,hne,_,hmin⟩ := prune_graph v (rationalBelow ∘ p) τ z A
    (fun a => a.1.property) hd hm
  exact ⟨hm,S,hS,hne,hmin⟩

end SarnakK.Overlap
