module

public import SarnakK.LabelKernel
public import SarnakK.LiftRegion
public import SarnakK.LabelledWalks

/-!
# From marked correlations to a region of prime-labelled walks

The analytic majorant is imposed on the original set of centres.
The subsequent choices of a pruned set, a bipartite pair and all four
layers are conclusions. The variables Y and L here are volumes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open SarnakK.RobustSet
open scoped Classical NumberField BigOperators

variable {α V : Type}

theorem labelled_region (E : Finset (α × α)) (z : α → V)
    (hs : ∀ a b, (a,b) ∈ E → (b,a) ∈ E)
    {A S : Finset V} (hsub : S ⊆ A) (hne : S.Nonempty)
    {Y L N C d ε a σ : ℝ} (hY : 0 < Y) (hL : 0 < L) (hN : 0 < N)
    (hcap : (A.card : ℝ) ≤ L) (hc : CutoffBounds (L / Y * C) d ε a σ)
    (hmin : ∀ x ∈ S, d * N ^ 2 ≤ ((outgoing E z S x).card : ℝ))
    (hmax : ∀ x ∈ S, ((outgoing E z S x).card : ℝ) ≤ N ^ 2)
    (F : V → V → ℝ)
    (hdom : ∀ x ∈ A, ∀ y ∈ A, Y / N ^ 2 * (edgeCount E z x y : ℝ) ≤ C + F x y)
    (hF : ∀ f : ↥A → ℝ, |(1 / Y) * ∑ x, f x * step (1 / Y) (fun i j : ↥A => F i.val j.val) f x| ≤
      ε * ((1 / Y) * ∑ x, f x ^ 2)) :
    ∃ U W : Finset ↥S, ∃ Z : ℕ → Finset ↥S,
      LiftRegion (1 / L) σ (firstDegree (L / Y * C) d) (layerDegree (L / Y * C) d σ)
        (3 / 4 * seedFloor (L / Y * C) d σ) (onSet (labelKernel E z S L N) (Z 4)) U W Z := by
  obtain ⟨G,hd,hG⟩ := labelKernel_majorant E z S hsub hY hL N F hdom hF
  obtain ⟨h₀,h₁⟩ := labelKernel_bounds E z S hL hN hmin hmax
  have hV : 0 < (Fintype.card ↥S : ℝ) := by
    rw [Fintype.card_coe]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hb : 1 / L * (Fintype.card ↥S : ℝ) ≤ 1 := by
    rw [Fintype.card_coe, div_mul_eq_mul_div, one_mul, div_le_iff₀ hL, one_mul]
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcap
  exact lift_region (by positivity) hV hb hc _ G (labelKernel_nonneg E z S hL N)
    (labelKernel_symm E z S hs L N) h₀ h₁ hd hG

def labelsWithin (E : Finset (α × α)) (z : α → V) (S : Finset V)
    (B : Finset ↥S) (x y : ↥S) : ℕ :=
  if x ∈ B ∧ y ∈ B then labelsOn E z S x y else 0

theorem within_kernel (E : Finset (α × α)) (z : α → V) (S : Finset V)
    (B : Finset ↥S) (L N : ℝ) :
    onSet (labelKernel E z S L N) B = walkKernel L N (labelsWithin E z S B) := by
  funext x y
  unfold onSet labelKernel walkKernel labelsWithin
  split <;> simp

theorem region_walks (E : Finset (α × α)) (z : α → V) (S : Finset V)
    {L N σ t₀ t β : ℝ} (hL : 0 < L) (hN : 0 < N)
    {U W : Finset ↥S} {Z : ℕ → Finset ↥S}
    (h : LiftRegion (1 / L) σ t₀ t β (onSet (labelKernel E z S L N) (Z 4)) U W Z)
    (B : Finset ↥S) (hB : B ⊆ U) (D : Finset ↥S) (hD : D ⊆ U)
    (hb : σ ≤ mass (1 / L) B) (hd : σ ≤ mass (1 / L) D) :
    β * (L * N ^ 8) ≤ (walkCount (labelsWithin E z S (Z 4)) B D 4 : ℝ) := by
  have hp := h.paths B hB D hD hb hd
  rw [within_kernel] at hp
  exact four_walk_count hL hN _ B D hp

variable {K : Type} [Field K] [NumberField K] {A P : Finset (𝓞 K)}
    {X : Type} [Fintype X] (v : ↥A × ↥P → X → ℂ)

/-- The mark-removal error and the comparison for the unpruned graph
are explicit inputs. No regularity or path assumption is made on the
subset selected by the correlation argument. -/
theorem prime_region (m : X → 𝓞 K) {Q h r : ℝ} {H : ℕ}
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
    {Y L C ε a σ : ℝ} (hY : 0 < Y) (hL : 0 < L) (hN : 0 < (P.card : ℝ))
    (hcap : (A.card : ℝ) ≤ L) (hc : CutoffBounds (L / Y * C) d ε a σ)
    (hbudget : (∑ x, ν x) * (E + ((A.card : ℝ) * P.card * Module.finrank ℚ K) * M +
      ((A.card : ℝ) * P.card * P.card) * τ + (2 * (d * (P.card : ℝ) ^ 2) * A.card) * M) <
        ((A.card : ℝ) * ρ) ^ 2)
    (F : 𝓞 K → 𝓞 K → ℝ)
    (hdom : ∀ x ∈ A, ∀ y ∈ A, Y / (P.card : ℝ) ^ 2 *
      (edgeCount (primeEdges v τ) (fun b => b.1.val) x y : ℝ) ≤ C + F x y)
    (hF : ∀ f : ↥A → ℝ, |(1 / Y) * ∑ x, f x * step (1 / Y) (fun i j : ↥A => F i.val j.val) f x| ≤
      ε * ((1 / Y) * ∑ x, f x ^ 2)) :
    ∃ S ⊆ A, S.Nonempty ∧ ∃ U W : Finset ↥S, ∃ Z : ℕ → Finset ↥S,
      LiftRegion (1 / L) σ (firstDegree (L / Y * C) d) (layerDegree (L / Y * C) d σ)
        (3 / 4 * seedFloor (L / Y * C) d σ)
        (onSet (labelKernel (primeEdges v τ) (fun b => b.1.val) S L P.card) (Z 4)) U W Z := by
  obtain ⟨_,S,hsub,hne,hmin⟩ := prime_core v m hr hgap hsep hprime hinj hp hl hs ν u hν hu
    hτ hM hbound hρ hrow herr (d := d * (P.card : ℝ) ^ 2)
    (mul_nonneg hc.dpos.le (sq_nonneg _)) hbudget
  refine ⟨S,hsub,hne,labelled_region (primeEdges v τ) (fun b => b.1.val)
    (fun _ _ he => primeEdges_symmetric v he) hsub hne hY hL hN hcap hc hmin ?_ F hdom hF⟩
  intro x _
  rw [sq]
  exact_mod_cast prime_row_bound v m hr hgap hsep hp hl hs τ S x

end SarnakK.Overlap
