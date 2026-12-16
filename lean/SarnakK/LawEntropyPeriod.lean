module

public import SarnakK.LawEntropyBudget
public import SarnakK.LawEntropySupport
public import SarnakK.LawEntropyTimed

/-!
# Reassembling the entropy step on a single residue period

Coherence with the period is an almost-everywhere statement on the
sampled law. It holds at once for all translations of the sites. Both
the input and the output error then use uniform averages over the sites,
with the input also averaged over the rows.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open MeasureTheory NumberField Filter CellLaw
open scoped BigOperators Classical

variable {K V S : Type} [Field K] [NumberField K] [Fintype V]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

def wordError (e : Coordinates K) (μ : Measure Y)
    (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (W : (𝓞 K ⧸ q) → ℝ)
    (v : V → 𝓞 K) (g : Y → V → ℝ) : ℝ :=
  ∫ y, 𝔼 i, W (readIdeal e q hq y.2 + Ideal.Quotient.mk q (v i)) *
    (prediction μ (v i : K) y - g y i)^2 ∂unitMass μ

variable [Fintype S] [DecidableEq S] {I : S → Type} [∀ s, Fintype (I s)]
    [∀ s, DecidableEq (I s)] (q : Ideal (𝓞 K)) (p : (Σ s, I s) → Ideal (𝓞 K))
    [∀ l, Fintype (𝓞 K ⧸ p l)]
    (hc : ∀ j, IsCoprime q (p j)) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
local notation "T" => (q ⊓ ⨅ i, p i)

def inputError (e : Coordinates K) (μ : Measure Y) (hT : T ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (v : V → 𝓞 K) (A : Y → V → (∀ s, I s) → ℝ) : ℝ :=
  ∫ y, 𝔼 i, 𝔼 d,
    let r := readIdeal e T hT y.2 + Ideal.Quotient.mk T (v i)
    rowMark p d (rowClass q p d r) * rowTailWeight q p hc hp d W r *
      (prediction μ (v i : K) y - A y i d)^2 ∂unitMass μ

omit [DecidableEq S] [∀ s, DecidableEq (I s)] [∀ j, Fintype (𝓞 K ⧸ p j)] in
theorem TimedSamples.public_coherence (h : TimedSamples e Ω R l μ)
    (hq : q ≠ ⊥) (hn : ∀ j, p j ≠ ⊥) (hT : T ≠ ⊥) :
    ∀ᵐ y ∂unitMass μ, ∀ v : 𝓞 K,
      IdealLaw.crt q p hc hp (readIdeal e T hT y.2 + Ideal.Quotient.mk T v) =
        (readIdeal e q hq y.2 + Ideal.Quotient.mk q v,
          fun j => readRows e p hn y j + Ideal.Quotient.mk (p j) v) := by
  have hq' : T ≤ q := inf_le_left
  have hp' (i) : T ≤ p i := inf_le_right.trans (iInf_le p i)
  apply unitMass_ae
  filter_upwards [h.readIdeal_factor hT hq hq',
    ae_all_iff.mpr (fun i => h.readIdeal_factor hT (hn i) (hp' i))] with y h₁ h₂
  intro v
  simp only [readRows,← h₁,← h₂]
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (readIdeal e T hT y.2)
  rw [← ha,← map_add,IdealLaw.crt_mk]
  simp only [map_add]
  rfl

omit [DecidableEq S] in
theorem TimedSamples.wordError_eq (h : TimedSamples e Ω R l μ)
    (hq : q ≠ ⊥) (hn : ∀ j, p j ≠ ⊥) (hT : T ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (v : V → 𝓞 K) (g : Y → V → ℝ) :
    let u := cellRecord q p e hq hn
    let z := stageResidues p (cellLabels q p) v
    let a := fun s i => (0 : 𝓞 K ⧸ p ⟨s,i⟩)
    let w := fun b : PublicCells q p => oldWeight q v W b.1
    wordError e μ T hT (combinedWeight q p hc hp W) v g =
      (∫ y, ∑ x, (w (u y) x * ∏ s, L (a s) (z (u y) x s)) *
        (prediction μ (v x : K) y - g y x)^2 ∂unitMass μ) := by
  intro u z a w
  refine integral_congr_ae ?_
  filter_upwards [h.public_coherence q p hc hp hq hn hT] with y hy
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [combinedWeight,hy]
  change W ((u y).1 + Ideal.Quotient.mk q (v i)) *
    (∏ s, L (a s) (z (u y) i s)) * _ / _ = _
  simp only [w,oldWeight,div_mul_eq_mul_div]

set_option maxHeartbeats 1400000 in
theorem TimedSamples.inputError_eq (h : TimedSamples e Ω R l μ)
    (hq : q ≠ ⊥) (hn : ∀ j, p j ≠ ⊥) (hT : T ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (v : V → 𝓞 K) (A : Y → V → (∀ s, I s) → ℝ) :
    let u := cellRecord q p e hq hn
    let z := stageResidues p (cellLabels q p) v
    let a := fun s i => (0 : 𝓞 K ⧸ p ⟨s,i⟩)
    let w := fun b : PublicCells q p => oldWeight q v W b.1
    inputError q p hc hp e μ hT W v A =
      (∫ y, ∑ x, ∑ d, stageWeights a z w (u y) x d *
        (prediction μ (v x : K) y - A y x d)^2 ∂unitMass μ) := by
  intro u z a w
  refine integral_congr_ae ?_
  filter_upwards [h.public_coherence q p hc hp hq hn hT] with y hy
  simp only [Fintype.expect_eq_sum_div_card,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
  let r := readIdeal e T hT y.2 + Ideal.Quotient.mk T (v i)
  have he : rowMark p d (rowClass q p d r) * rowTailWeight q p hc hp d W r =
      W ((u y).1 + Ideal.Quotient.mk q (v i)) * ∏ s, first (a s) (d s) (z (u y) i s) := by
    have hh := stageRaw_factor q p hc hp d W r
    rw [rowTailWeight,← mul_assoc,mul_comm (rowMark _ _ _),← hh]
    dsimp only [r,stageRaw]
    rw [hy]
    rfl
  rw [he]
  simp only [stageWeights,stageRow,w,oldWeight]
  ring

variable [Nonempty V] [∀ s, Nontrivial (I s)] [Fintype (𝓞 K ⧸ q)]
    [∀ j, Nontrivial (𝓞 K ⧸ p j)]
local notation "cap" => ((2:ℝ) ^ Fintype.card S)⁻¹

set_option maxHeartbeats 3000000 in
theorem TimedSamples.entropy_period (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ) (hμ : 0 < μ.real Set.univ)
    (hq : q ≠ ⊥) (hn : ∀ j, p j ≠ ⊥) (hT : T ≠ ⊥)
    (v : V → 𝓞 K) (hv : Function.Injective v)
    (hd : ∀ (d : ∀ s, I s) (t : S) (i : I t), d t ≠ i → ∀ x y,
      Ideal.absNorm (Ideal.span {v x - v y}) <
        (∏ s, Ideal.absNorm (p ⟨s,d s⟩)) * Ideal.absNorm (p ⟨t,i⟩))
    (W : (𝓞 K ⧸ q) → ℝ) {M : ℝ} (hM : 0 ≤ M) (hw : ∀ b, 0 ≤ W b)
    (hW : ∀ b, W b ≤ M) (ht : (𝔼 b, W b) ≤ 1)
    (A : S → ℝ) (hA : ∀ s i, (Ideal.absNorm (p ⟨s,i⟩) : ℝ) ≤ A s)
    {H : Type} [Fintype H] [Nonempty H]
    (msg : Y → (∀ s, I s) → H) (ha : ∀ d x, MeasurableSet {y | msg y d = x})
    {c θ : ℝ} (hc₀ : 0 ≤ c) (hc' : Real.log (Fintype.card H) ≤ c) (hθ : 0 < θ)
    (f : (∀ s, I s) → PublicCells q p → V → H → ℝ) (hf : ∀ d b x z, |f d b x z| ≤ 1) :
    let u := cellRecord q p e hq hn
    let F := fun y i d => f d (u y) i (msg y d)
    let B := ∏ s, slotPenalty (fun s i => 𝓞 K ⧸ p ⟨s,i⟩) A s
    ∃ D : Finset (V → ℝ), D.Nonempty ∧
      Real.log (2 * (D.card : ℝ)) ≤
        Real.log (2 * (Ideal.absNorm q : ℝ)) + (∑ j, Real.log (Ideal.absNorm (p j))) +
          θ * ((∏ s, (Fintype.card (I s) : ℝ)) * c) ∧
      (∀ w ∈ D, ∀ x, |w x| ≤ 1) ∧
      ∃ g : Y → V → ℝ, Measurable g ∧ (∀ y, g y ∈ D) ∧
        Real.sqrt (wordError e μ T hT (combinedWeight q p hc hp W) v g) ≤
          Real.sqrt (inputError q p hc hp e μ hT W v F) +
          2 * Real.sqrt cap + Real.sqrt (Real.sqrt
            (8 * (((M / Fintype.card V) * (∏ s, A s) * B) * cap * c / θ))) := by
  intro u F B
  obtain ⟨D,hD,hcost,hbound,g,hg,hmem,herr⟩ :=
    h.entropy_dictionary q p hs hμ hq hn hc hp v hv hd W hM hw hW ht A hA
      (H := fun _ => H) msg ha (fun _ => c) (fun _ => hc') hθ f hf
  refine ⟨D,hD,?_,hbound,g,hg,hmem,?_⟩
  · simpa only [PublicCells,public_cost,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Fintype.card_pi,Nat.cast_prod] using hcost
  have hsize (s : S) (i : I s) : (Fintype.card (𝓞 K ⧸ p ⟨s,i⟩) : ℝ) ≤ A s := by
    rw [ideal_quotient_card]
    exact hA _ _
  have hi := stage_information (fun s i => 𝓞 K ⧸ p ⟨s,i⟩) A
    (div_nonneg hM (Nat.cast_nonneg (α := ℝ) (Fintype.card V)))
    (show 0 ≤ cap by positivity) hc₀ hθ hsize
  rw [h.wordError_eq q p hc hp hq hn hT W v g,h.inputError_eq q p hc hp hq hn hT W v F]
  exact herr.trans (add_le_add le_rfl (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hi (by norm_num)))))

end SarnakK.OrdinaryLaw
