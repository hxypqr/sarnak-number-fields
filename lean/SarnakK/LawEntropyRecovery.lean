module

public import SarnakK.LawEntropyAveraged
public import SarnakK.LawEntropyTimed

/-!
# The preceding prediction loss on a number-field window

At this step the old word is already fixed. It may depend on every
residue of the state. The average is only over the choices of fresh
cells and their row labels. Each site translates all the residues,
including those of the old weight.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open MeasureTheory NumberField Filter CellLaw
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

theorem TimedSamples.unit_crt (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ) (hμ : 0 < μ.real Set.univ)
    {L : Type} [Fintype L] [DecidableEq L] {q : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ q)]
    {p : L → Ideal (𝓞 K)} [∀ j, Fintype (𝓞 K ⧸ p j)]
    (hq : q ≠ ⊥) (hn : ∀ j, p j ≠ ⊥) (hc : ∀ j, IsCoprime q (p j))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (g : (𝓞 K ⧸ q) → (∀ j, 𝓞 K ⧸ p j) → ℝ) :
    Integrable (fun y : Y => g (readIdeal e q hq y.2) (readRows e p hn y)) (unitMass μ) ∧
    (∫ y, g (readIdeal e q hq y.2) (readRows e p hn y) ∂unitMass μ) =
      𝔼 b, 𝔼 z, g b z := by
  obtain ⟨hi,hg⟩ := h.public_crt hs hq hn hc hp g
  refine ⟨unitMass_integrable hμ hi,?_⟩
  rw [unitMass_integral,hg,← mul_assoc,inv_mul_cancel₀ hμ.ne',one_mul]

variable {S V : Type} [Fintype V] [Nonempty V] [Fintype S] [DecidableEq S]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    [∀ s j, Nontrivial (I s j)] (q : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ q)]
    (p : Labels J I → Ideal (𝓞 K)) [∀ j, Fintype (𝓞 K ⧸ p j)]
    [∀ j, Nontrivial (𝓞 K ⧸ p j)]

set_option maxHeartbeats 3000000 in
theorem TimedSamples.average_row_error (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ) (hμ : 0 < μ.real Set.univ)
    (hq : q ≠ ⊥) (hn : ∀ j, p j ≠ ⊥) (hc : ∀ j, IsCoprime q (p j))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (x : ∀ s, J s → ℝ) (v : S → ℝ)
    (hv : ∀ s, 0 < v s) (hx : ∀ s j, 0 < x s j)
    (hm : ∀ s, v s ≤ ∑ j, cellMass (I s) (x s) j)
    (hl : ∀ s j i, x s j ≤ (Ideal.absNorm (p ⟨s,⟨j,i⟩⟩) : ℝ))
    (hi : ∀ s j i, (Ideal.absNorm (p ⟨s,⟨j,i⟩⟩) : ℝ) ≤ 2 * x s j)
    (hcell : ∀ s j, cellMass (I s) (x s) j ≤ (v s)⁻¹)
    (hsmall : ∑ s, (v s)⁻¹ ≤ 1/12)
    (W : (𝓞 K ⧸ q) → ℝ) (hw : ∀ b, 0 ≤ W b) (ht : (𝔼 b, W b) ≤ 1)
    (a : V → 𝓞 K) (g : Y → V → ℝ) (hg : Measurable g) (hb : ∀ y i, |g y i| ≤ 1) :
    let w := fun i (b : 𝓞 K ⧸ q) => W (b + Ideal.Quotient.mk q (a i))
    let t := fun (i : V) (j : Labels J I) => Ideal.Quotient.mk (p j) (a i)
    let r := fun s j i => (0 : 𝓞 K ⧸ p ⟨s,⟨j,i⟩⟩)
    let E := fun i y => (prediction μ (a i : K) y - g y i)^2
    ∑ j, tupleWeight I x j * (∫ y, 𝔼 i, w i (readIdeal e q hq y.2) *
      rowPenalty (Q := fun j => 𝓞 K ⧸ p j) r j (readRows e p hn y + t i) *
      E i y ∂unitMass μ) ≤
    (∫ y, 𝔼 i, w i (readIdeal e q hq y.2) * E i y ∂unitMass μ) +
      4 * Real.sqrt (12 * ∑ s, (v s)⁻¹) := by
  intro w t r E
  have ht' (i : V) : (𝔼 b, w i b) ≤ 1 :=
    le_trans (le_of_eq (Fintype.expect_equiv (Equiv.addRight (Ideal.Quotient.mk q (a i)))
      (w i) W (fun _ => rfl))) ht
  refine replace_mixture (unitMass μ) (fun y : Y => readIdeal e q hq y.2)
    (readRows e p hn) (h.unit_crt hs hμ hq hn hc hp) w (fun _ _ => hw _) ht'
    (tupleWeight I x)
    (fun i j z => rowPenalty (Q := fun l => 𝓞 K ⧸ p l) r j (z + t i)) ?_ E ?_ ?_
  · intro i
    refine rowPenalty_moment (Q := fun l => 𝓞 K ⧸ p l) x r v hv hx hm ?_ ?_ hcell hsmall (t i)
    · intro s j k
      rw [ideal_quotient_card]
      exact hl s j k
    · intro s j k
      rw [ideal_quotient_card]
      exact hi s j k
  · exact fun i => (((prediction_measurable μ (a i : K)).sub
      ((measurable_pi_apply i).comp hg)).pow_const 2).aestronglyMeasurable
  intro i
  filter_upwards [unitMass_ae (prediction_bound μ (a i : K))] with y hy
  have hle : |prediction μ (a i : K) y - g y i| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [hy,hb y i])
  change |(prediction μ (a i : K) y - g y i)^2| ≤ 4
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans (by norm_num)

end SarnakK.OrdinaryLaw
