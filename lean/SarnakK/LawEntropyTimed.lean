module

public import SarnakK.LawEntropyIteration
public import SarnakK.LawEntropyNorm
public import SarnakK.LawEntropyCRT
public import SarnakK.PredictionProduct

/-!
# The dictionary step at a sampled number-field window

The input is a finite family of preceding messages on the sampled law,
with prescribed readings along the rows. The public residues are read
directly from that law. Coprimality, a norm gap and the mean of the old
periodic weight suffice for the mass, overlap and row-cap hypotheses.
The target is the actual exterior prediction at each translated site.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

theorem prediction_integrable_sq (μ : Measure Y) [IsFiniteMeasure μ] (r : K) :
    Integrable (fun y => (prediction μ r y)^2) μ := by
  refine Integrable.of_bound ((prediction_measurable μ r).pow_const 2).aestronglyMeasurable 1 ?_
  filter_upwards [prediction_bound μ r] with y hy
  rw [norm_pow,Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) hy

variable {V S : Type} [Fintype V] [Nonempty V] [Fintype S] [DecidableEq S]
    {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    [∀ s, Nontrivial (I s)] (q : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ q)]
    (p : (Σ s, I s) → Ideal (𝓞 K))
    [∀ l, Fintype (𝓞 K ⧸ p l)] [∀ l, Nontrivial (𝓞 K ⧸ p l)]

def oldWeight (v : V → 𝓞 K) (W : (𝓞 K ⧸ q) → ℝ) (b : 𝓞 K ⧸ q) (x : V) : ℝ :=
  W (b + Ideal.Quotient.mk q (v x)) / Fintype.card V

omit [NumberField K] in
theorem oldWeight_mean (v : V → 𝓞 K) (W : (𝓞 K ⧸ q) → ℝ) :
    (𝔼 b, ∑ x, oldWeight q v W b x) = 𝔼 b, W b := by
  have he (x : V) : (𝔼 b, W (b + Ideal.Quotient.mk q (v x))) = 𝔼 b, W b :=
    Fintype.expect_equiv (Equiv.addRight (Ideal.Quotient.mk q (v x))) _ _ (fun _ => rfl)
  rw [Finset.expect_sum_comm]
  simp only [oldWeight,← Finset.expect_div,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

local notation "cap" => ((2:ℝ) ^ Fintype.card S)⁻¹

set_option maxHeartbeats 3000000 in
theorem TimedSamples.entropy_dictionary (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ) (hμ : 0 < μ.real Set.univ)
    (hq : q ≠ ⊥) (hn : ∀ j, p j ≠ ⊥) (hc : ∀ j, IsCoprime q (p j))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (v : V → 𝓞 K) (hv : Function.Injective v)
    (hd : ∀ (d : ∀ s, I s) (t : S) (i : I t), d t ≠ i → ∀ x y,
      Ideal.absNorm (Ideal.span {v x - v y}) <
        (∏ s, Ideal.absNorm (p ⟨s,d s⟩)) * Ideal.absNorm (p ⟨t,i⟩))
    (W : (𝓞 K ⧸ q) → ℝ) {M : ℝ} (hM : 0 ≤ M) (hw : ∀ b, 0 ≤ W b)
    (hW : ∀ b, W b ≤ M) (ht : (𝔼 b, W b) ≤ 1)
    (A : S → ℝ) (hA : ∀ s i, (Ideal.absNorm (p ⟨s,i⟩) : ℝ) ≤ A s)
    {H : (∀ s, I s) → Type} [∀ d, Fintype (H d)] [∀ d, Nonempty (H d)]
    (msg : Y → ∀ d, H d) (ha : ∀ d x, MeasurableSet {y | msg y d = x})
    (c : (∀ s, I s) → ℝ) (hc' : ∀ d, Real.log (Fintype.card (H d)) ≤ c d)
    {θ : ℝ} (hθ : 0 < θ)
    (f : ∀ d, PublicCells q p → V → H d → ℝ) (hf : ∀ d b x z, |f d b x z| ≤ 1) :
    let u := cellRecord q p e hq hn
    let z := stageResidues p (cellLabels q p) v
    let a := fun s i => (0 : 𝓞 K ⧸ p ⟨s,i⟩)
    let w := fun b : PublicCells q p => oldWeight q v W b.1
    let U := stageBound (fun s i => 𝓞 K ⧸ p ⟨s,i⟩) (M / Fintype.card V) A
    ∃ D : Finset (V → ℝ), D.Nonempty ∧
      Real.log (2 * (D.card : ℝ)) ≤
        Real.log (2 * (Fintype.card (PublicCells q p) : ℝ)) + θ * ∑ d, c d ∧
      (∀ g ∈ D, ∀ x, |g x| ≤ 1) ∧
      ∃ g : Y → V → ℝ, Measurable g ∧ (∀ y, g y ∈ D) ∧
        Real.sqrt (∫ y, ∑ x, (w (u y) x * ∏ s, L (a s) (z (u y) x s)) *
          (prediction μ (v x : K) y - g y x)^2 ∂unitMass μ) ≤
        Real.sqrt (∫ y, ∑ x, ∑ d, stageWeights a z w (u y) x d *
          (prediction μ (v x : K) y - f d (u y) x (msg y d))^2 ∂unitMass μ) +
        2 * Real.sqrt cap + Real.sqrt (Real.sqrt
          (8 * ((∑ d, U d * cap * c d) / θ))) := by
  intro u z a w U
  let _ := unitMass_prob hμ
  have hmass := h.stage_mass q p hs hμ hq hn hc hp a v (oldWeight q v W)
  rw [oldWeight_mean] at hmass
  have hnn (b : PublicCells q p) (x : V) : 0 ≤ w b x :=
    div_nonneg (hw _) (Nat.cast_nonneg _)
  have hmax (b : PublicCells q p) (x : V) : w b x ≤ M / Fintype.card V :=
    div_le_div_of_nonneg_right (hW _) (Nat.cast_nonneg _)
  have hsize (s : S) (i : I s) : (Fintype.card (𝓞 K ⧸ p ⟨s,i⟩) : ℝ) ≤ A s := by
    rw [ideal_quotient_card]
    exact hA _ _
  have hsep := rowHits_by_norm p hp (cellLabels q p) v a hv hd
  obtain ⟨D,hD,hcost,hbound,g,hg,hmem,herr⟩ :=
    stage_dictionary (unitMass μ) a z w (div_nonneg hM (Nat.cast_nonneg _)) hnn hmax
      A hsize hsep u msg (cellRecord_measurable q p e hq hn) ha
      (hmass.trans_le ht) c hc' hθ f hf
  exact ⟨D,hD,hcost,hbound,g,hg,hmem,herr (fun x => prediction μ (v x : K))
    (fun _ => unitMass_integrable hμ integrable_condExp)
    (fun x => unitMass_integrable hμ (prediction_integrable_sq μ (v x : K)))⟩

end SarnakK.OrdinaryLaw
