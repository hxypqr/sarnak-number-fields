module

public import SarnakK.AnalyticKCases
public import SarnakK.KaiKZeta

/-! # Classical Dedekind completion with the exact discriminant and signature -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField InfinitePlace Complex
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- Standard completed zeta function with both poles removed. The Gamma
factors follow Deligne's convention, so the extra constant 2 at each
complex place has no effect on the symmetry. The order bound here is
weaker than classical order one. Only the absolutely convergent series
uses Mathlib's dedekindZeta. -/
def DedekindEquation (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ Ξ : ℂ → ℂ, Differentiable ℂ Ξ ∧ QuadraticOrder Ξ ∧ (∀ s, Ξ (1-s) = Ξ s) ∧
    ∀ s : ℂ, 1 < s.re →
      Ξ s = s*(s-1) * ((NumberField.discr K).natAbs:ℂ)^(s/2) *
        (Gammaℝ s)^nrRealPlaces K * (Gammaℂ s)^nrComplexPlaces K * dedekindZeta K s

theorem normType_profile (t : ℝ) (s : ℂ) :
    (normType K t).profile s =
      (Gammaℝ (s-(t:ℂ)*I))^nrRealPlaces K * (Gammaℂ (s-(t:ℂ)*I))^nrComplexPlaces K := by
  rw [InfinityType.profile,InfinitePlace.prod_eq_prod_mul_prod]
  congr 1
  · have h (v : {w : InfinitePlace K // w.IsReal}) :
        (normType K t).factor v.val s = Gammaℝ (s-(t:ℂ)*I) := by
      simp [InfinityType.factor,InfinityType.argument,InfinityType.offset,normType,
        v.property,sub_eq_add_neg]
    simp only [h,Finset.prod_const,Finset.card_univ,nrRealPlaces]
  have h (v : {w : InfinitePlace K // w.IsComplex}) :
      (normType K t).factor v.val s = Gammaℂ (s-(t:ℂ)*I) := by
    simp [InfinityType.factor,InfinityType.argument,InfinityType.offset,normType,
      InfinitePlace.not_isReal_iff_isComplex.mpr v.property,sub_eq_add_neg]
  simp only [h,Finset.prod_const,Finset.card_univ,nrComplexPlaces]

def normalizedDedekind (K : Type) [Field K] [NumberField K] (s : ℂ) :=
  completedSeries (1 : HeckeCharacter K) ⟨0,0⟩ (conductorScale (1 : Ideal (𝓞 K))) (some 0) s

theorem normalizedDedekind_eq (K : Type) [Field K] [NumberField K]
    (s : ℂ) (hs : 1 < s.re) :
    normalizedDedekind K s =
      s*(s-1) * ((NumberField.discr K).natAbs:ℂ)^(s/2) *
      (Gammaℝ s)^nrRealPlaces K * (Gammaℂ s)^nrComplexPlaces K * dedekindZeta K s := by
  rw [normalizedDedekind,completedSeries,conductorScale_one,ofReal_natCast,
    ← normType_zero,normType_profile,((trivial_idelic K).series_zeta s hs).tsum_eq]
  simp only [completionPoles,ofReal_zero,zero_mul,add_zero,sub_zero]
  ring

theorem DedekindEquation.normalized (h : DedekindEquation K) :
    ∃ Ξ : ℂ → ℂ, Differentiable ℂ Ξ ∧ QuadraticOrder Ξ ∧ (∀ s, Ξ (1-s) = Ξ s) ∧
      ∀ s : ℂ, 1 < s.re → Ξ s = normalizedDedekind K s := by
  obtain ⟨Ξ,hd,hg,hr,he⟩ := h
  exact ⟨Ξ,hd,hg,hr,fun s hs => (he s hs).trans (normalizedDedekind_eq K s hs).symm⟩

theorem DedekindEquation.trivial (h : DedekindEquation K) : ZetaCompletion K := by
  obtain ⟨Ξ,hd,_,_,he⟩ := h.normalized
  exact ⟨_,Ξ,(trivial_idelic K).conductor_one.scale_pos,hd,he⟩

theorem IdelicPower.completed_shift {χ : HeckeCharacter K} {t : ℝ}
    (h : IdelicPower χ t) {s : ℂ} (hs : 1 < s.re) :
    completedSeries χ (normType K t) (conductorScale (1 : Ideal (𝓞 K))) (some t) s =
      twistScalar (conductorScale (1 : Ideal (𝓞 K))) t * normalizedDedekind K (s-(t:ℂ)*I) := by
  let q := conductorScale (1 : Ideal (𝓞 K))
  have hq : 0 < q := h.conductor_one.scale_pos
  have hp : (q:ℂ)^(s/2) = twistScalar q t * (q:ℂ)^((s-(t:ℂ)*I)/2) := by
    have hn := ofReal_ne_zero.mpr hq.ne'
    rw [twistScalar,cpow_def_of_ne_zero hn,cpow_def_of_ne_zero hn,
      ofReal_log hq.le,← exp_add]
    congr 1
    ring
  have hs' : 1 < (s-(t:ℂ)*I).re := by simpa
  rw [completedSeries,normType_profile,(h.series_zeta s hs).tsum_eq,hp,
    normalizedDedekind_eq K _ hs',← ofReal_natCast,← conductorScale_one]
  simp only [completionPoles]
  unfold q
  ring

end SarnakK.Hecke
