module

public import SarnakK.LawEntropyTransport

/-!
# Averaging the transported errors of all rows

A fixed older dictionary is used for every row. Only the map into
the old state and the position read from the old word vary with the
row. The bound is the earlier loss with an extra average of the
remaining marks, times a common volume factor.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped BigOperators Classical

variable {K V J S : Type} [Field K] [NumberField K] [Fintype V] [Fintype J] [Nonempty J]
    [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (q : Ideal (𝓞 K)) (p : (Σ s, I s) → Ideal (𝓞 K))
    [∀ l, Fintype (𝓞 K ⧸ p l)] [∀ l, Nontrivial (𝓞 K ⧸ p l)]
    (hc : ∀ l, IsCoprime q (p l)) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
local notation "T" => (q ⊓ ⨅ l, p l)
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ρ : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]

def penaltyError (e : Coordinates K) (ρ : Measure Y) (hq : q ≠ ⊥) (hn : ∀ l, p l ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (u : J → 𝓞 K) (g : Y → J → ℝ) : ℝ :=
  ∫ y, 𝔼 i : J, W (readIdeal e q hq y.2 + Ideal.Quotient.mk q (u i)) *
    (𝔼 d : (∀ s, I s), remainingMark p d (fun l => readRows e p hn y l + Ideal.Quotient.mk (p l) (u i))) *
    (prediction ρ (u i : K) y - g y i)^2 ∂unitMass ρ

variable [Fintype (𝓞 K ⧸ (q ⊓ ⨅ j, p j))]

omit [Nonempty J] [∀ l, Nontrivial (𝓞 K ⧸ p l)] in
theorem TimedSamples.penaltyError_eq (h : TimedSamples e Ψ R (U : Filter ℕ) ρ)
    (hm : 0 < ρ.real Set.univ)
    (hq : q ≠ ⊥) (hn : ∀ l, p l ≠ ⊥) (hT : T ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (u : J → 𝓞 K) (g : Y → J → ℝ)
    (hg : Measurable g) (hb : ∀ y i, |g y i| ≤ 1) :
    penaltyError q p e ρ hq hn W u g =
      𝔼 d : (∀ s, I s), wordError e ρ T hT (rowTailWeight q p hc hp d W) u g := by
  let F (d : ∀ s, I s) (i : J) := siteSquare e ρ hT (rowTailWeight q p hc hp d W) (u i)
    (fun y => g y i)
  have hi (d : ∀ s, I s) (i : J) : Integrable (F d i) (unitMass ρ) :=
    unitMass_integrable hm (siteSquare_integrable e ρ hT _ _ _
      ((measurable_pi_apply i).comp hg) (fun y => hb y i))
  change _ = 𝔼 d : (∀ s, I s), ∫ y, 𝔼 i : J, F d i y ∂unitMass ρ
  rw [← integral_rows (fun d y => 𝔼 i : J, F d i y) (fun d => integrable_rows _ (hi d))]
  refine integral_congr_ae ?_
  filter_upwards [h.public_coherence q p hc hp hq hn hT] with y hy
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun i _ => ?_
  simp only [F,siteSquare,rowTailWeight,hy,← Finset.expect_mul,← Finset.mul_expect]

variable [∀ d, Fintype (𝓞 K ⧸ rowModulus p d)]
    {a : (∀ s, I s) → 𝓞 K} {v : V → 𝓞 K} {u : J → 𝓞 K}

set_option maxHeartbeats 2500000 in
theorem TimedSamples.transport_batch (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop) (hm : 0 < μ.real Set.univ)
    (hρ : TimedSamples e Ψ R (U : Filter ℕ) ρ) (hΨ : Bornology.IsBounded Ψ)
    (hr : 0 < ρ.real Set.univ)
    (hq : q ≠ ⊥) (hn : ∀ l, p l ≠ ⊥) (hT : T ≠ ⊥)
    (hs : ∀ d, (timeMul e (a d)) ⁻¹' Ω ⊆ Ψ)
    (C : ∀ d, RowCover (rowModulus p d) (a d) v u) (hv : Function.Injective v)
    (W : (𝓞 K ⧸ q) → ℝ) (hw : ∀ b, 0 ≤ W b)
    (hu : ∀ t, IsUnit t → ∀ b, W (t * b) = W b)
    (g : Y → J → ℝ) (hg : Measurable g) (hG : ∀ y i, |g y i| ≤ 1)
    {η : ℝ} (hsize : ∀ d, (μ.real Set.univ)⁻¹ *
      ((Ideal.absNorm (rowModulus p d) : ℝ)^2 * Fintype.card J / Fintype.card V) ≤
      η * (ρ.real Set.univ)⁻¹) :
    inputError q p hc hp e μ hT W v (fun y x d => coverWord e (C d) g y x) ≤
      η * penaltyError q p e ρ hq hn W u g := by
  let B (d : ∀ s, I s) := rowTailWeight q p hc hp d W
  have hB (d : ∀ s, I s) (r) : 0 ≤ B d r :=
    mul_nonneg (hw _) (Finset.prod_nonneg fun s _ => U_nonneg _ _ _)
  have hle (d : ∀ s, I s) : T ≤ rowModulus p d :=
    inf_le_right.trans (le_iInf fun s => iInf_le p ⟨s,d s⟩)
  let F (d : ∀ s, I s) (x : V) := siteSquare e μ hT (markedWeight (hle d) (B d)) (v x)
    (fun y => coverWord e (C d) g y x)
  have hi (d : ∀ s, I s) (x : V) : Integrable (F d x) (unitMass μ) :=
    unitMass_integrable hm (coverWord_integrable e μ (C d) hT (hle d) (B d) g hg hG x)
  change (∫ y, 𝔼 x : V, 𝔼 d : (∀ s, I s), F d x y ∂unitMass μ) ≤ _
  have he (y) : (𝔼 x, 𝔼 d, F d x y) = 𝔼 d, 𝔼 x, F d x y :=
    Finset.expect_comm _ _ (fun x d => F d x y)
  simp only [he]
  rw [integral_rows _ (fun d => integrable_rows _ (hi d)),
    hρ.penaltyError_eq q p hc hp hr hq hn hT W u g hg hG,Finset.mul_expect]
  exact Finset.expect_le_expect (s := Finset.univ) fun d _ =>
    h.transport_row hΩ hb hR hρ hΨ (hs d) (C d) hv hT (hle d) (B d) (hB d)
      (rowTailWeight_dilate q p hc hp d W hu (C d).generated) g hg hG (hsize d)

end SarnakK.OrdinaryLaw
