module

public import SarnakK.SlotCRT

/-!
# Removing the averaged new mark from a preceding loss

The old weight is public. The loss itself can inspect all fresh residues
and every other coordinate. A second moment only for the fresh mark on
the uniform product law suffices for the replacement estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open MeasureTheory Filter
open scoped BigOperators Classical NumberField

variable {Ω T Z : Type} [MeasurableSpace Ω] [Fintype T] [Fintype Z] [Nonempty Z]

theorem deviation_expect (g : Z → ℝ) {δ : ℝ} (hd : (𝔼 z, (g z - 1)^2) ≤ δ) :
    (𝔼 z, |g z - 1|) ≤ Real.sqrt δ := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun z => |g z - 1|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,Fintype.expect_const] at h
  exact Real.le_sqrt_of_sq_le (h.trans hd)

theorem replace_public_loss (μ : Measure Ω) (u : Ω → T) (z : Ω → Z)
    (hj : ∀ f : T → Z → ℝ, Integrable (fun y => f (u y) (z y)) μ ∧
      (∫ y, f (u y) (z y) ∂μ) = 𝔼 b, 𝔼 x, f b x)
    (w : T → ℝ) (hw : ∀ b, 0 ≤ w b) (ht : (𝔼 b, w b) ≤ 1)
    (g : Z → ℝ) {δ : ℝ} (hd : (𝔼 x, (g x - 1)^2) ≤ δ)
    (F : Ω → ℝ) (hf : AEStronglyMeasurable F μ) (hb : ∀ᵐ y ∂μ, |F y| ≤ 4) :
    Integrable (fun y => w (u y) * g (z y) * F y) μ ∧
    Integrable (fun y => w (u y) * F y) μ ∧
    |(∫ y, w (u y) * g (z y) * F y ∂μ) - (∫ y, w (u y) * F y ∂μ)| ≤
      4 * Real.sqrt δ := by
  have hi (f : T → Z → ℝ) : Integrable (fun y => f (u y) (z y) * F y) μ := by
    have h := (hj f).1
    refine (h.norm.mul_const 4).mono' (h.aestronglyMeasurable.mul hf) ?_
    filter_upwards [hb] with y hy
    rw [norm_mul,Real.norm_eq_abs (F y)]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have h₁ := hi (fun b x => w b * g x)
  have h₂ := hi (fun b _ => w b)
  refine ⟨h₁,h₂,?_⟩
  rw [← integral_sub h₁ h₂,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  let H (b : T) (x : Z) := w b * |g x - 1| * 4
  refine (integral_mono_ae (h₁.sub h₂).norm (hj H).1 ?_).trans ?_
  · filter_upwards [hb] with y hy
    change ‖w (u y) * g (z y) * F y - w (u y) * F y‖ ≤ H (u y) (z y)
    rw [← sub_mul,← mul_sub_one,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hw _)]
    exact mul_le_mul_of_nonneg_left hy (mul_nonneg (hw _) (abs_nonneg _))
  rw [(hj H).2]
  simp only [H,← Finset.expect_mul,← Finset.mul_expect]
  rw [mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => abs_nonneg _) ht).trans
      (deviation_expect g hd)) (by norm_num)

variable {S : Type} [Fintype S] [DecidableEq S]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    [∀ s j, Nontrivial (I s j)]
    {Q : Labels J I → Type} [∀ l, Fintype (Q l)] [∀ l, Nontrivial (Q l)]

def newMark (b : S → Bool) (x : ∀ s, J s → ℝ)
    (r : ∀ s j i, Q ⟨s,⟨j,i⟩⟩) (z : ∀ l, Q l) : ℝ :=
  ∏ s, slot (b s) (slotWeights (I s) (x s)) (r s)
    (fun j i => z ⟨s,⟨j,i⟩⟩)

theorem newMark_bound (b : S → Bool) (x : ∀ s, J s → ℝ)
    (r : ∀ s j i, Q ⟨s,⟨j,i⟩⟩) (v : S → ℝ)
    (hv : ∀ s, 0 < v s) (hx : ∀ s j, 0 < x s j)
    (hm : ∀ s, v s ≤ ∑ j, cellMass (I s) (x s) j)
    (hl : ∀ s j i, x s j ≤ (Fintype.card (Q ⟨s,⟨j,i⟩⟩) : ℝ))
    (hi : ∀ s j i, (Fintype.card (Q ⟨s,⟨j,i⟩⟩) : ℝ) ≤ 2 * x s j)
    (hc : ∀ s, b s = true → ∀ j, cellMass (I s) (x s) j ≤ (v s)⁻¹)
    (hsmall : ∑ s, (v s)⁻¹ ≤ 1/12) :
    (𝔼 z, (newMark (Q := Q) b x r z - 1)^2) ≤ 12 * ∑ s, (v s)⁻¹ := by
  have h := nominal_mark_variance (Z := fun s j i => Q ⟨s,⟨j,i⟩⟩)
    b x r v hv hx hm hl hi hc hsmall
  exact le_trans (le_of_eq (Fintype.expect_equiv (splitResidues Q) _ _ (fun _ => rfl))) h

end SarnakK.CellLaw
