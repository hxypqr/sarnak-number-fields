module

public import SarnakK.AnalyticKPinned
public import SarnakK.AnalyticKZeta

/-! # One scalar completed equation handles all the norm characters -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Complex
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem DedekindEquation.norm_completed (hz : DedekindEquation K)
    {χ : HeckeCharacter K} {t : ℝ} (ht : IdelicPower χ t) :
    ∃ (ε : ℂ) (Ξ : ℂ → ℂ), ‖ε‖ = 1 ∧ Differentiable ℂ Ξ ∧ QuadraticStrip Ξ ∧
      ∀ s : ℂ, 1 < s.re →
        Ξ s = completedSeries χ (normType K t) (conductorScale (1 : Ideal (𝓞 K))) (some t) s ∧
        Ξ (1-s) * ε = completedSeries χ⁻¹ (normType K t).dual
          (conductorScale (1 : Ideal (𝓞 K))) ((some t).map Neg.neg) s := by
  obtain ⟨Ξ,hd,hg,hr,he⟩ := hz.normalized
  let q := conductorScale (1 : Ideal (𝓞 K))
  let c := twistScalar q t
  have hc : ‖c‖ = 1 := twistScalar_norm _ _
  have hn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  refine ⟨(c⁻¹)^2,fun s => c * Ξ (s-(t:ℂ)*I),by rw [norm_pow,norm_inv,hc,inv_one,one_pow],
    differentiable_const _ |>.mul (hd.comp (differentiable_id.sub_const _)),?_,?_⟩
  · simpa only [sub_eq_add_neg] using
      (QuadraticStrip.const c).mul (hg.translate (-((t:ℂ)*I))).strip
  intro s hs
  dsimp only
  constructor
  · rw [ht.completed_shift hs,he _ (by simpa)]
  rw [normType_dual, Option.map_some,ht.inverse.completed_shift hs,twistScalar_neg,
    show 1-s-(t:ℂ)*I = 1 - (s - ((-t:ℝ):ℂ)*I) by rw [ofReal_neg]; ring,hr,
    he _ (by simpa)]
  change c * _ * (c⁻¹)^2 = c⁻¹ * _
  field_simp

/-- The non-norm input here is the uncompleted formula and growth
statement with fixed source references in CharBridgeEquation. The
remaining classical input is exactly the scalar Dedekind equation. -/
theorem NonNormEquation.with_zeta (hn : NonNormEquation K) (hz : DedekindEquation K) :
    CompletedHecke K := hn.with_norm (fun ht => hz.norm_completed ht)

end SarnakK.Hecke
