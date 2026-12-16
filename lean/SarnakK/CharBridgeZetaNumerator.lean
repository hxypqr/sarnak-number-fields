module

public import SarnakK.CharBridgeUniformRight

/-! # Reduction of every norm branch to one entire Dedekind numerator -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


open Filter Topology

/-- The entire pole-cleared numerator. Mathlib's Dedekind series occurs
only in the region of absolute convergence. -/
def ZetaNumerator (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  Differentiable ℂ Z ∧ ∀ s : ℂ, 1 < s.re → Z s = (s-1) * dedekindZeta K s

theorem Regularized.norm_numerator {χ : HeckeCharacter K} (D : Regularized χ)
    {t : ℝ} (h : IdelicPower χ t) :
    ZetaNumerator K (fun s => D.F (s+(t:ℂ)*Complex.I)) := by
  refine ⟨D.entire.comp (differentiable_id.add_const _),fun s hs => ?_⟩
  have hs' : 1 < (s+(t:ℂ)*Complex.I).re := by simpa
  dsimp only
  rw [D.normalized _ hs',D.norm_pole t h.coefficient,D.norm_eq_zeta t h.coefficient s hs,
    poleFactor,add_sub_add_right_eq_sub,mul_comm]

theorem ZetaNumerator.unique {Z W : ℂ → ℂ}
    (h : ZetaNumerator K Z) (h' : ZetaNumerator K W) : Z = W := by
  have h₁ : AnalyticOnNhd ℂ Z univ := fun z _ => h.1.analyticAt z
  have h₂ : AnalyticOnNhd ℂ W univ := fun z _ => h'.1.analyticAt z
  have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hn : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    hU.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)
  apply h₁.eq_of_eventuallyEq h₂ (z₀ := 2)
  filter_upwards [hn] with z hz
  exact (h.2 _ hz).trans (h'.2 _ hz).symm

theorem zeta_numerator (H : Hypothesis K) : ∃ Z : ℂ → ℂ, ZetaNumerator K Z := by
  obtain ⟨D⟩ := regularize H (1 : HeckeCharacter K)
  have h : IdelicPower (1 : HeckeCharacter K) 0 := by
    intro x
    rw [zero_mul,Circle.exp_zero]
    rfl
  exact ⟨_,D.norm_numerator h⟩

theorem ZetaNumerator.shift {Z : ℂ → ℂ} (h : ZetaNumerator K Z)
    {χ : HeckeCharacter K} (D : Regularized χ) {t : ℝ} (ht : IdelicPower χ t) (s : ℂ) :
    D.F s = Z (s-(t:ℂ)*Complex.I) := by
  simp only [h.unique (D.norm_numerator ht),sub_add_cancel]

end SarnakK.Hecke