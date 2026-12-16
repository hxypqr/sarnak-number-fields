module

public import SarnakK.RowBridgeJointFit
public import SarnakK.FiniteMixture

/-!
# Integrating the two-stage fit and restoring the original sample mass
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit
open scoped Classical BigOperators

variable {X D I : Type} [MeasurableSpace X] {μ : Measure X} [Fintype D] [Fintype I]

theorem average_loss_bound (f : D → X → ℝ) (b : D → ℝ)
    (h : ∀ d, Integrable (f d) μ ∧ (∫ y, f d y ∂μ) ≤ b d) :
    Integrable (fun y => 𝔼 d, f d y) μ ∧
    (∫ y, 𝔼 d, f d y ∂μ) ≤ 𝔼 d, b d :=
  ⟨integrable_rows _ (fun d => (h d).1),
    (integral_rows _ (fun d => (h d).1)).trans_le (Finset.expect_le_expect fun d _ => (h d).2)⟩

theorem wordCost_mono {a b c d e A B C D E : ℝ}
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) (he : e ≤ E) :
    wordCost a b c d e ≤ wordCost A B C D E := by
  unfold wordCost
  gcongr

theorem integral_wordCost {a b c d e : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ) (he : Integrable e μ) :
    Integrable (fun y => wordCost (a y) (b y) (c y) (d y) (e y)) μ ∧
      (∫ y, wordCost (a y) (b y) (c y) (d y) (e y) ∂μ) =
        wordCost (∫ y, a y ∂μ) (∫ y, b y ∂μ) (∫ y, c y ∂μ) (∫ y, d y ∂μ) (∫ y, e y ∂μ) := by
  have h₁ : Integrable (fun y => 2048 * (b y + a y)) μ := (hb.add ha).const_mul 2048
  have h₂ : Integrable (fun y => 2048 * (b y + a y) + 256 * c y) μ := h₁.add (hc.const_mul 256)
  have h₃ : Integrable (fun y => 2048 * (b y + a y) + 256 * c y + 128 * d y) μ := h₂.add (hd.const_mul 128)
  refine ⟨h₃.add (he.const_mul 8),?_⟩
  unfold wordCost
  rw [integral_add h₃ (he.const_mul 8),integral_add h₂ (hd.const_mul 128),
    integral_add h₁ (hc.const_mul 256)]
  simp only [integral_const_mul,integral_add hb ha]

set_option maxHeartbeats 1000000 in
theorem integral_fitting [IsFiniteMeasure μ] (hm : 0 < μ.real Set.univ)
    (F a : X → ℝ) (b c : D → X → ℝ) (d e : I → X → ℝ) (g : X → ℝ)
    {A δ : ℝ} (B C : D → ℝ) (D' E : I → ℝ)
    (hi : Integrable F μ) (ha : Integrable a (unitMass μ) ∧ (∫ y, a y ∂unitMass μ) ≤ A)
    (hb : ∀ i, Integrable (b i) (unitMass μ) ∧ (∫ y, b i y ∂unitMass μ) ≤ B i)
    (hc : ∀ i, Integrable (c i) (unitMass μ) ∧ (∫ y, c i y ∂unitMass μ) ≤ C i)
    (hd : ∀ i, Integrable (d i) (unitMass μ) ∧ (∫ y, d i y ∂unitMass μ) ≤ D' i)
    (he : ∀ i, Integrable (e i) (unitMass μ) ∧ (∫ y, e i y ∂unitMass μ) ≤ E i)
    (hg : Integrable g (unitMass μ) ∧ (∫ y, g y ∂unitMass μ) ≤ δ)
    (hf : ∀ᵐ y ∂unitMass μ, F y ≤ wordCost (a y) (𝔼 i, b i y) (𝔼 i, c i y)
      (𝔼 i, d i y) (𝔼 i, e i y) + g y) :
    (∫ y, F y ∂μ) ≤ μ.real Set.univ * (wordCost A (𝔼 i, B i) (𝔼 i, C i)
      (𝔼 i, D' i) (𝔼 i, E i) + δ) := by
  obtain ⟨ib,hb'⟩ := average_loss_bound b B hb
  obtain ⟨ic,hc'⟩ := average_loss_bound c C hc
  obtain ⟨id',hd'⟩ := average_loss_bound d D' hd
  obtain ⟨ie,he'⟩ := average_loss_bound e E he
  obtain ⟨iw,hw⟩ := integral_wordCost ha.1 ib ic id' ie
  rw [← inv_mul_le_iff₀ hm,← unitMass_integral]
  refine le_trans (integral_mono_ae (unitMass_integrable hm hi) (iw.add hg.1) hf) ?_
  simp only [Pi.add_apply]
  rw [integral_add iw hg.1,hw]
  exact add_le_add (wordCost_mono ha.2 hb' hc' hd' he') hg.2

end SarnakK.OrdinaryLaw
