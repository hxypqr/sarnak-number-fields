module

public import SarnakK.AnalyticKInversion

/-! # Local parameters and finite conductor of every norm twist -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField InfinitePlace.Completion NormedSpace
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

/-- The local derivative of the logarithm of the archimedean modulus. -/
def flowReal (z : V) (w : InfinitePlace K) : ℝ :=
  if h : w.IsReal then z.1 ⟨w,h⟩
  else (z.2 ⟨w,InfinitePlace.not_isReal_iff_isComplex.mp h⟩).re

theorem flow_norm_at (z : V) (r : ℝ) (w : InfinitePlace K) :
    ‖(flowUnit z r).val.val.1 w‖ = Real.exp (r * flowReal z w) := by
  let x := (flowUnit z r).val.val.1
  have h : InfiniteAdeleRing.ringEquiv_mixedSpace K x = exp (r • z) :=
    flowUnit_projection z r
  by_cases hw : w.IsReal
  · let v : {u : InfinitePlace K // u.IsReal} := ⟨w,hw⟩
    let e : V →+* ℝ := (Pi.evalRingHom (fun _ => ℝ) v).comp (RingHom.fst _ _)
    have he : Continuous e := (continuous_apply v).comp continuous_fst
    have hu := (congrArg e h).trans (map_exp e he _)
    change extensionEmbeddingOfIsReal hw (x w) = exp (r • z.1 v) at hu
    change ‖x w‖ = _
    rw [← (isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero (map_zero _) _,hu,
      ← Real.exp_eq_exp_ℝ,smul_eq_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      flowReal,dite_eq_left hw]
  · let v : {u : InfinitePlace K // u.IsComplex} := ⟨w,InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
    let e : V →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) v).comp (RingHom.snd _ _)
    have he : Continuous e := (continuous_apply v).comp continuous_snd
    have hu := (congrArg e h).trans (map_exp e he _)
    change extensionEmbedding w (x w) = exp (r • z.2 v) at hu
    change ‖x w‖ = _
    rw [← (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) _,hu,
      ← Complex.exp_eq_exp_ℂ,Complex.norm_exp,Complex.smul_re,smul_eq_mul,flowReal,dite_eq_right hw]

omit [NumberField K] in
theorem flowReal_radial (v w : InfinitePlace K) :
    flowReal (InfinityType.radial v) w = if w = v then 1 else 0 := by
  by_cases he : w = v
  · subst w
    by_cases hv : v.IsReal <;> simp [flowReal, InfinityType.radial,hv]
  by_cases hw : w.IsReal <;> by_cases hv : v.IsReal <;>
    simp [flowReal, InfinityType.radial,hw,hv,he,Subtype.ext_iff]

omit [NumberField K] in
theorem flowReal_rotation (v : InfinitePlace K) (hv : v.IsComplex) (w : InfinitePlace K) :
    flowReal (InfinityType.rotation v hv) w = 0 := by
  by_cases he : w = v
  · subst w
    simp [flowReal, InfinityType.rotation,InfinitePlace.not_isReal_iff_isComplex.mpr hv]
  have hn {h : w.IsComplex} :
      (⟨w,h⟩ : {w : InfinitePlace K // w.IsComplex}) ≠ ⟨v,hv⟩ :=
    fun e => he (congrArg Subtype.val e)
  by_cases hw : w.IsReal <;> simp [flowReal, InfinityType.rotation,hw,Pi.single_eq_of_ne hn]

variable {χ : HeckeCharacter K} {t : ℝ}

def normType (K : Type) [Field K] [NumberField K] (t : ℝ) : InfinityType K :=
  ⟨fun _ => -t,0⟩

theorem IdelicPower.parameters (h : IdelicPower χ t) : (normType K t).Parameters χ := by
  have h₀ (z : V) (r : ℝ) : ‖(flowUnit z r).val.val.2‖ = 1 := by
    refine (NumberField.FiniteAdeleRing.norm_eq_finprod_of_unit
      (1 : (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ)).trans ?_
    change (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ‖(1:v.adicCompletion K)‖) = 1
    simp
  constructor
  · intro v r
    rw [h,h₀,mul_one,InfiniteAdeleRing.norm_def,Finset.prod_eq_single v]
    · rw [flow_norm_at,flowReal_radial,ite_eq_left rfl,mul_one,Real.log_pow,Real.log_exp]
      unfold normType
      congr 1
      ring
    · intro w _ hw
      simp [flow_norm_at,flowReal_radial,hw]
    simp
  intro v hv r
  rw [h,h₀,mul_one,InfiniteAdeleRing.norm_def]
  simp [flow_norm_at,flowReal_rotation,normType]

theorem IdelicPower.conductor_one (h : IdelicPower χ t) :
    ConductorIdeal χ 1 := by
  refine ⟨by simp,fun v => ?_⟩
  have hm : multiplicity v.asIdeal 1 = 0 := by
    rw [multiplicity,emultiplicity_of_one_right (by simpa using v.isPrime.ne_top)]
    rfl
  rw [hm]
  exact ⟨fun u hu _ => h.unramified v u hu,fun _ _ => Nat.zero_le _⟩

theorem IdelicPower.inverse (h : IdelicPower χ t) : IdelicPower χ⁻¹ (-t) := by
  intro x
  rw [neg_mul,Circle.exp_neg,← h x]
  rfl

theorem trivial_idelic (K : Type) [Field K] [NumberField K] :
    IdelicPower (1 : HeckeCharacter K) 0 := by
  intro x
  rw [zero_mul,Circle.exp_zero]
  rfl

end SarnakK.Hecke
