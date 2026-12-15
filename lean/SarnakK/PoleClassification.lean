module

public import SarnakK.HeckeRegular
public import SarnakK.PrincipalPole

/-!
# Testing the external norm-character alternative on the chosen continuation

The external alternative below is a consequence of the non-norm
continuation and the norm twist formula in Rogerhu12/hecke-seven-eighths.
It is separate from Hypothesis. See the proof guide for the pinned sources.

Equality of the two Dirichlet series on the original half-plane
identifies the entire functions after clearing the possible pole.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField Filter Topology Set
open SarnakK.ColourMatrix SarnakK.Frequency

def NormAlternative (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ χ : HeckeCharacter K,
    (∃ t : ℝ, ∀ J : Ideal (𝓞 K), J ≠ ⊥ →
      coeff χ J = (Ideal.absNorm J : ℂ) ^ ((t : ℂ) * I)) ∨
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s : ℂ, 1 < s.re →
      HasSum (fun J : Ideal (𝓞 K) => coeff χ J * (Ideal.absNorm J : ℂ) ^ (-s)) (E s)

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

theorem Regularized.norm_lower (D : Regularized χ) (z : ℂ) (hz : 2 ≤ z.re) :
    ‖D.f z‖ ≤ ‖D.F z‖ := by
  rw [D.normalized z (by linarith), norm_mul]
  refine le_mul_of_one_le_right (norm_nonneg _) ?_
  cases h : D.pole with
  | none => simp [poleFactor]
  | some p =>
    have hp := D.pole_re p h
    change 1 ≤ ‖z - p‖
    refine le_trans ?_ ((le_abs_self _).trans (abs_re_le_norm (z - p)))
    rw [sub_re]
    linarith

theorem Regularized.coeff_of_pole (D : Regularized χ) (hc : NormAlternative K)
    {p : ℂ} (hp : D.pole = some p) :
    ∃ t : ℝ, ∀ J : Ideal (𝓞 K), J ≠ ⊥ →
      coeff χ J = (Ideal.absNorm J : ℂ) ^ ((t : ℂ) * I) := by
  rcases hc χ with h | ⟨E,hE,hs⟩
  · exact h
  let g := fun z => E z * (z - p)
  have hd : Differentiable ℂ g := hE.mul (differentiable_id.sub_const p)
  have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have hn : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    hU.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)
  have hf : D.F =ᶠ[𝓝 2] g := by
    filter_upwards [hn] with z hz
    rw [D.normalized z hz, (D.series z hz).unique (hs z hz), hp, poleFactor]
  have h1 : AnalyticOnNhd ℂ D.F univ := fun z _ => D.entire.analyticAt z
  have h2 : AnalyticOnNhd ℂ g univ := fun z _ => hd.analyticAt z
  have he := h1.eq_of_eventuallyEq h2 hf
  exact (D.free p (by rw [D.pole_re p hp]; norm_num) (by rw [he]; simp [g])).elim

theorem Regularized.pole_test (D : Regularized χ) (hc : NormAlternative K)
    {b : ℕ} (hb : 0 < b) (ψ : MulChar (labelRing K b) ℂ)
    (φ : mixedEmbedding.mixedSpace K → ℂ) (h1 : φ 1 = 1)
    (hhom : ∀ r : ℝ, 0 < r → ∀ p : 𝓞 K, p ≠ 0 → φ (r • arch K p) = φ (arch K p))
    (hcont : ∀ x, mixedEmbedding.norm x ≠ 0 → ContinuousAt φ x)
    (hext : ∀ x : 𝓞 K, x ≠ 0 → IsUnit (reduceLabel K b x) →
      coeff χ (Ideal.span {x}) = ψ (reduceLabel K b x) * φ (arch K x))
    {p : ℂ} (hp : D.pole = some p) :
    ψ = 1 ∧ ∀ x, mixedEmbedding.norm x ≠ 0 → φ x = 1 := by
  obtain ⟨t,ht⟩ := D.coeff_of_pole hc hp
  refine (principal_pole hb ψ φ h1 hhom hcont (t := t) ?_).2
  intro x hx hu
  have hJ : Ideal.span ({x} : Set (𝓞 K)) ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hn : (Ideal.absNorm (Ideal.span {x}) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hJ)
  rw [← hext x hx hu, ht _ hJ, Complex.cpow_def_of_ne_zero hn, ← Complex.natCast_log,
    Complex.ofReal_mul]
  congr 1
  ring

end SarnakK.Hecke
