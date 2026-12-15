module

public import SarnakK.PrimeGraph

/-!
# Multiplicities on the graph of centres

Restriction to a set of centres commutes with counting labels. In a row
of the prime graph the two labels determine the edge, even though the
centres alone need not determine it.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical NumberField BigOperators

variable {α V : Type}

def bundle (E : Finset (α × α)) (z : α → V) (x y : V) : Finset (α × α) :=
  E.filter fun e => z e.1 = x ∧ z e.2 = y

def edgeCount (E : Finset (α × α)) (z : α → V) (x y : V) : ℕ :=
  (bundle E z x y).card

theorem edgeCount_pos (E : Finset (α × α)) (z : α → V) (x y : V) :
    0 < edgeCount E z x y ↔ ∃ a b, (a,b) ∈ E ∧ z a = x ∧ z b = y := by
  rw [edgeCount, Finset.card_pos]
  constructor
  · rintro ⟨⟨a,b⟩,he⟩
    exact ⟨a,b,Finset.mem_filter.mp he⟩
  · rintro ⟨a,b,he⟩
    exact ⟨(a,b),Finset.mem_filter.mpr he⟩

theorem edgeCount_symm (E : Finset (α × α)) (z : α → V)
    (hs : ∀ a b, (a,b) ∈ E → (b,a) ∈ E) (x y : V) :
    edgeCount E z x y = edgeCount E z y x := by
  have hle (u w : V) : edgeCount E z u w ≤ edgeCount E z w u := by
    refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
    · rintro ⟨a,b⟩ he
      obtain ⟨hab,ha,hb⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hs a b hab,hb,ha⟩
    · intro a _ b _ he
      simpa using congrArg Prod.swap he
  exact le_antisymm (hle x y) (hle y x)

theorem edgeCount_row (E : Finset (α × α)) (z : α → V) (S : Finset V) (x : ↥S) :
    (∑ y : ↥S, edgeCount E z x.val y.val) = (outgoing E z S x.val).card := by
  rw [Finset.sum_coe_sort S (edgeCount E z x.val)]
  have hf (y : V) : edgeCount E z x.val y =
      ∑ e ∈ E, if z e.1 = x.val ∧ z e.2 = y then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp [edgeCount, bundle]
  simp_rw [hf]
  rw [Finset.sum_comm]
  have he (e : α × α) :
      (∑ y ∈ S, if z e.1 = x.val ∧ z e.2 = y then (1 : ℕ) else 0) =
      if (z e.1 ∈ S ∧ z e.2 ∈ S) ∧ z e.1 = x.val then (1 : ℕ) else 0 := by
    by_cases h : z e.1 = x.val
    · simp [h, x.property]
    · simp [h]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp [outgoing, induced, Finset.filter_filter]

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

/-- Inject the outgoing edges into the ordered pairs of prime labels. -/
theorem row_pair_bound {v : I × J → X → ℂ}
    (ht : UniqueTargets v Prod.snd) (E : Finset ((I × J) × (I × J)))
    (he : E ⊆ active v) (z : I → V) (hz : Function.Injective z)
    (S : Finset V) (x : V) :
    (outgoing E (fun a => z a.1) S x).card ≤ Fintype.card J * Fintype.card J := by
  rw [← Fintype.card_prod, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun e : (I × J) × (I × J) => (e.1.2,e.2.2))
    (fun _ _ => Finset.mem_univ _) ?_
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
  obtain ⟨hab',ha⟩ := Finset.mem_filter.mp hab
  obtain ⟨hcd',hc⟩ := Finset.mem_filter.mp hcd
  have hac : a = c := Prod.ext (hz (ha.trans hc.symm)) (congrArg Prod.fst heq)
  subst c
  exact Prod.ext rfl (ht a b d (he (Finset.mem_filter.mp hab').1)
    (he (Finset.mem_filter.mp hcd').1) (congrArg (fun e : J × J => e.2) heq))

variable {K : Type} [Field K] [NumberField K] {A P : Finset (𝓞 K)}
    (v : ↥A × ↥P → X → ℂ)

omit [NumberField K] in
theorem prime_row_bound (m : X → 𝓞 K) {Q h r : ℝ} {H : ℕ}
    (hr : 0 < r) (hgap : 4 * Q * h < r * H) (hsep : SeparatedCentres A H)
    (hp : ∀ q ∈ P, ∀ φ : K →+* ℂ, ‖φ (q : K)‖ ≤ Q)
    (hl : ∀ q ∈ P, ∀ φ : K →+* ℂ, r ≤ ‖φ (q : K)‖)
    (hs : ∀ a x, v a x ≠ 0 → ∀ φ : K →+* ℂ,
      ‖φ ((a.2.val * m x : 𝓞 K) : K) - φ (a.1.val : K)‖ ≤ h)
    (τ : ℝ) (S : Finset (𝓞 K)) (x : 𝓞 K) :
    (outgoing (primeEdges v τ) (fun a => a.1.val) S x).card ≤ P.card * P.card := by
  have ht : UniqueTargets v (fun a => a.2.val) := by
    refine unique_of_spacing (fun a : ↥A × ↥P => a.2.val) (fun a => a.1.val)
      m hr hgap (fun a => hp _ a.2.property) (fun a => hl _ a.2.property) ?_ ?_ hs
    · exact fun a b he hf => Prod.ext (Subtype.ext hf) (Subtype.ext he)
    · exact fun b c => hsep _ b.1.property _ c.1.property
  have ht' : UniqueTargets v Prod.snd := fun a b c hb hc he =>
    ht a b c hb hc (congrArg Subtype.val he)
  simpa only [Fintype.card_coe] using row_pair_bound ht' (primeEdges v τ)
    (fun e he => ((graph_spec (v := v) (lab := fun a => rationalBelow a.2.val)
      (τ := τ) (e := e)).mp he).1) (fun i => i.val) Subtype.val_injective S x

end SarnakK.Overlap
