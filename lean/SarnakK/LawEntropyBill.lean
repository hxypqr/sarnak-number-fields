module

public import SarnakK.LawEntropySigned
public import SarnakK.LawEntropyState

/-!
# The signed row loss with an auxiliary periodic factor

The common period refines the row, the old period and all auxiliary
labels. At this point no independence of these moduli is necessary.
Only the old weight and the auxiliary factor have to be invariant
under multiplication by the row generator.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K V J L : Type} [Field K] [NumberField K]
    {T P q : Ideal (𝓞 K)} {p : L → Ideal (𝓞 K)}
    {a : 𝓞 K} {v : V → 𝓞 K} {u : J → 𝓞 K}
local notation "Y" => TimedOrbit K

def periodExtra (ht : T ≤ q) (hl : ∀ i, T ≤ p i) (W : (𝓞 K ⧸ q) → ℝ)
    (F : (∀ i, 𝓞 K ⧸ p i) → ℝ) (r : 𝓞 K ⧸ T) : ℝ :=
  W (Ideal.Quotient.factor ht r) * F (fun i => Ideal.Quotient.factor (hl i) r)

omit [NumberField K] in
theorem periodExtra_dilate (ht : T ≤ q) (hl : ∀ i, T ≤ p i) (W : (𝓞 K ⧸ q) → ℝ)
    (F : (∀ i, 𝓞 K ⧸ p i) → ℝ) (hcop : IsCoprime q (Ideal.span {a}))
    (hw : ∀ t, IsUnit t → ∀ b, W (t * b) = W b)
    (hf : ∀ z, F (fun i => Ideal.Quotient.mk (p i) a * z i) = F z) (r : 𝓞 K ⧸ T) :
    periodExtra ht hl W F (Ideal.Quotient.mk T a * r) = periodExtra ht hl W F r := by
  simp only [periodExtra,map_mul,Ideal.Quotient.factor_mk,hw _ (prefix_unit hcop)]
  exact congrArg (_ * ·) (hf (fun i => Ideal.Quotient.factor (hl i) r))

variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {l : Filter ℕ} [l.NeBot]
    {μ ρ : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [Fintype L]

theorem TimedSamples.periodExtra_at (h : TimedSamples e Ω R l μ)
    (hq : q ≠ ⊥) (hn : ∀ i, p i ≠ ⊥) (hT : T ≠ ⊥)
    (ht : T ≤ q) (hl : ∀ i, T ≤ p i) (W : (𝓞 K ⧸ q) → ℝ)
    (F : (∀ i, 𝓞 K ⧸ p i) → ℝ) :
    ∀ᵐ y ∂unitMass μ, ∀ x : 𝓞 K,
      periodExtra ht hl W F (readIdeal e T hT y.2 + Ideal.Quotient.mk T x) =
        W (readIdeal e q hq y.2 + Ideal.Quotient.mk q x) * extraAt e p hn F y x := by
  apply unitMass_ae
  filter_upwards [h.readIdeal_factor hT hq ht,
    ae_all_iff.mpr (fun i => h.readIdeal_factor hT (hn i) (hl i))] with y h₁ h₂ x
  simp only [periodExtra,map_add,Ideal.Quotient.factor_mk,h₁,h₂,extraAt,readRows]

variable [Fintype J] [Nonempty J] [Fintype V]

def extraError (e : Coordinates K) (ρ : Measure Y) (hq : q ≠ ⊥) (p : L → Ideal (𝓞 K))
    (hn : ∀ i, p i ≠ ⊥) (W : (𝓞 K ⧸ q) → ℝ) (F : (∀ i, 𝓞 K ⧸ p i) → ℝ)
    (u : J → 𝓞 K) (g : Y → J → ℝ) : ℝ :=
  ∫ y, 𝔼 i, W (readIdeal e q hq y.2 + Ideal.Quotient.mk q (u i)) *
    extraAt e p hn F y (u i) * (prediction ρ (u i : K) y - g y i)^2 ∂unitMass ρ

omit [Nonempty J] in
theorem TimedSamples.extraError_period (h : TimedSamples e Ψ R l ρ)
    (hq : q ≠ ⊥) (hn : ∀ i, p i ≠ ⊥) (hT : T ≠ ⊥)
    (ht : T ≤ q) (hl : ∀ i, T ≤ p i) (W : (𝓞 K ⧸ q) → ℝ)
    (F : (∀ i, 𝓞 K ⧸ p i) → ℝ) (u : J → 𝓞 K) (g : Y → J → ℝ) :
    extraError e ρ hq p hn W F u g = wordError e ρ T hT (periodExtra ht hl W F) u g := by
  refine integral_congr_ae ?_
  filter_upwards [h.periodExtra_at hq hn hT ht hl W F] with y hy
  exact Finset.expect_congr rfl fun i _ => congrArg (· * _) (hy (u i)).symm

def signedLoss (e : Coordinates K) (μ : Measure Y) (hq : q ≠ ⊥)
    (p : L → Ideal (𝓞 K)) (hn : ∀ i, p i ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (C : RowCover P a v u) (F : (∀ i, 𝓞 K ⧸ p i) → ℝ)
    (D : Finset (J → ℝ)) (g : Y → J → ℝ) (hmem : ∀ y, g y ∈ D) (y : Y) : ℝ :=
  RecordFit.loss (rowBillWeight e hq p hn W C.ne F v y)
    (signedRow C (signedPick e C D g hmem y).val) (fun x => prediction μ (v x : K) y)

set_option maxHeartbeats 1500000 in
omit [Fintype J] [Nonempty J] in
theorem TimedSamples.signedLoss_eq (h : TimedSamples e Ω R l μ)
    (hq : q ≠ ⊥) (hn : ∀ i, p i ≠ ⊥) (hT : T ≠ ⊥) (ht : T ≤ q)
    (hl : ∀ i, T ≤ p i) (hp : T ≤ P) (W : (𝓞 K ⧸ q) → ℝ) (C : RowCover P a v u)
    (F : (∀ i, 𝓞 K ⧸ p i) → ℝ) (D : Finset (J → ℝ)) (g : Y → J → ℝ)
    (hmem : ∀ y, g y ∈ D) :
    signedLoss e μ hq p hn W C F D g hmem =ᵐ[unitMass μ] fun y =>
      𝔼 x, siteSquare e μ hT (markedWeight hp (periodExtra ht hl W F)) (v x)
        (fun z => coverWord e C g z x) y := by
  filter_upwards [h.periodExtra_at hq hn hT ht hl W F,
    unitMass_ae (h.readIdeal_factor hT C.ne hp)] with y hy hz
  unfold signedLoss RecordFit.loss RecordFit.sites
  rw [signedPick_value]
  refine Finset.expect_congr rfl fun x _ => ?_
  simp only [siteSquare,markedWeight,rowBillWeight,principalHit,hy,
    map_add,Ideal.Quotient.factor_mk,hz]
  ring

set_option maxHeartbeats 2200000 in
theorem TimedSamples.signedLoss_bound (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop) (hm : 0 < μ.real Set.univ)
    (hρ : TimedSamples e Ψ R (U : Filter ℕ) ρ) (hΨ : Bornology.IsBounded Ψ)
    (hs : (timeMul e a) ⁻¹' Ω ⊆ Ψ)
    (hq : q ≠ ⊥) (hn : ∀ i, p i ≠ ⊥) (hT : T ≠ ⊥)
    (ht : T ≤ q) (hl : ∀ i, T ≤ p i) (hp : T ≤ P) (hcop : IsCoprime q P)
    (W : (𝓞 K ⧸ q) → ℝ) (hw : ∀ b, 0 ≤ W b)
    (hu : ∀ t, IsUnit t → ∀ b, W (t * b) = W b)
    (C : RowCover P a v u) (hv : Function.Injective v)
    (F : (∀ i, 𝓞 K ⧸ p i) → ℝ) (hf : ∀ z, 0 ≤ F z)
    (hinv : ∀ z, F (fun i => Ideal.Quotient.mk (p i) a * z i) = F z)
    (D : Finset (J → ℝ)) (g : Y → J → ℝ) (hmem : ∀ y, g y ∈ D)
    (hg : Measurable g) (hG : ∀ y i, |g y i| ≤ 1)
    {η : ℝ} (hsize : (μ.real Set.univ)⁻¹ *
      ((Ideal.absNorm P : ℝ)^2 * Fintype.card J / Fintype.card V) ≤ η * (ρ.real Set.univ)⁻¹) :
    Integrable (signedLoss e μ hq p hn W C F D g hmem) (unitMass μ) ∧
    (∫ y, signedLoss e μ hq p hn W C F D g hmem y ∂unitMass μ) ≤
      η * extraError e ρ hq p hn W F u g := by
  let _ := quotientAlphabet hT
  let _ := quotientAlphabet C.ne
  have he := h.signedLoss_eq hq hn hT ht hl hp W C F D g hmem
  have hc : IsCoprime q (Ideal.span {a}) := by rw [C.generated]; exact hcop
  constructor
  · exact (unitMass_integrable hm (integrable_rows _
      (coverWord_integrable e μ C hT hp (periodExtra ht hl W F) g hg hG))).congr he.symm
  rw [integral_congr_ae he,hρ.extraError_period hq hn hT ht hl W F]
  exact h.transport_row hΩ hb hR hρ hΨ hs C hv hT hp (periodExtra ht hl W F)
    (fun _ => mul_nonneg (hw _) (hf _)) (periodExtra_dilate ht hl W F hc hu hinv)
    g hg hG hsize

end SarnakK.OrdinaryLaw
