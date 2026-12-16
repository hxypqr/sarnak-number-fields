module

public import SarnakK.CharBridgeConvexity
public import SarnakK.CharBridgeContinuation
public import SarnakK.CharBridgeShiftPole

/-! # Uniform absolute convergence and agreement with regularizations -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


open Filter Topology

/-- A single right-hand bound for all Hecke series, also for dual characters. -/
def RightBound (K : Type) [Field K] [NumberField K] (A : ℝ) : Prop :=
  ∀ χ : HeckeCharacter K, ∀ s : ℂ, 5/4 ≤ s.re → ‖∑' J, idealTerm χ s J‖ ≤ A

theorem right_bound (h : Hypothesis K) : ∃ A : ℝ, 1 ≤ A ∧ RightBound K A := by
  obtain ⟨D⟩ := regularize h (1 : HeckeCharacter K)
  have hs : Summable (idealTerm (1 : HeckeCharacter K) (5/4)) :=
    (D.series (5/4) (by norm_num)).summable
  let A := ∑' J, ‖idealTerm (1 : HeckeCharacter K) (5/4) J‖
  refine ⟨max 1 A, le_max_left _ _, fun χ s h₀ => ?_⟩
  refine le_trans ?_ (le_max_right 1 A)
  obtain ⟨E⟩ := regularize h χ
  have ht : Summable (idealTerm χ s) := (E.series s (by linarith)).summable
  refine (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum ?_ hs.norm)
  intro J
  by_cases hj : J = ⊥
  · simp [hj,idealTerm_bot]
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hj)
  have hn' : (1:ℝ) ≤ Ideal.absNorm J := by exact_mod_cast hn
  rw [idealTerm,idealTerm,norm_mul,norm_mul,Complex.norm_natCast_cpow_of_pos hn,
    Complex.norm_natCast_cpow_of_pos hn]
  refine mul_le_mul (coeff_le_trivial _ _) (Real.rpow_le_rpow_of_exponent_le hn' ?_)
    (by positivity) (norm_nonneg _)
  simpa using h₀

theorem RightBound.regularized {A : ℝ} (h : RightBound K A) {χ : HeckeCharacter K}
    (D : Regularized χ) {s : ℂ} (hs : 5/4 ≤ s.re) : ‖D.f s‖ ≤ A := by
  rw [← (D.series s (by linarith)).tsum_eq]
  exact h _ _ hs

theorem Regularized.eq_entire {χ : HeckeCharacter K} (D : Regularized χ)
    {L : ℂ → ℂ} (hd : Differentiable ℂ L)
    (hs : ∀ s : ℂ, 1 < s.re → HasSum (idealTerm χ s) (L s)) : D.F = L := by
  have hp : Differentiable ℂ (poleFactor D.pole) := by
    cases D.pole with
    | none => exact differentiable_const _
    | some p => exact differentiable_id.sub_const p
  have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hn : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    hU.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)
  have hf : D.F =ᶠ[𝓝 2] (fun z => L z * poleFactor D.pole z) := by
    filter_upwards [hn] with z hz
    rw [D.normalized z hz, (D.series z hz).unique (hs z hz)]
  have h₁ : AnalyticOnNhd ℂ D.F univ := fun z _ => D.entire.analyticAt z
  have h₂ : AnalyticOnNhd ℂ (fun z => L z * poleFactor D.pole z) univ :=
    fun z _ => (hd.mul hp).analyticAt z
  have he := h₁.eq_of_eventuallyEq h₂ hf
  cases h : D.pole with
  | none => simpa [h,poleFactor] using he
  | some p =>
    exact (D.free p (by rw [D.pole_re p h]; norm_num) (by rw [he]; simp [h,poleFactor])).elim

end SarnakK.Hecke