module

public import SarnakK.AnalyticKFlow

/-! # Localizations of radial and angular flows at the infinite places -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField InfinitePlace.Completion NormedSpace
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

def flowCoordinate (z : V) (w : InfinitePlace K) : ℂ :=
  if h : w.IsReal then (z.1 ⟨w,h⟩ : ℂ)
  else z.2 ⟨w,InfinitePlace.not_isReal_iff_isComplex.mp h⟩

theorem flow_at (z : V) (r : ℝ) (w : InfinitePlace K) :
    extensionEmbedding w ((flowUnit z r).val.val.1 w) =
      Complex.exp (r * flowCoordinate z w) := by
  let x := (flowUnit z r).val.val.1
  have h : InfiniteAdeleRing.ringEquiv_mixedSpace K x = exp (r • z) :=
    flowUnit_projection z r
  by_cases hw : w.IsReal
  · let v : {u : InfinitePlace K // u.IsReal} := ⟨w,hw⟩
    let e : V →+* ℝ := (Pi.evalRingHom (fun _ => ℝ) v).comp (RingHom.fst _ _)
    have he : Continuous e := (continuous_apply v).comp continuous_fst
    have hu := (congrArg e h).trans (map_exp e he _)
    change extensionEmbeddingOfIsReal hw (x w) = exp (r • z.1 v) at hu
    change extensionEmbedding w (x w) = _
    rw [← extensionEmbeddingOfIsReal_apply hw,hu,← Real.exp_eq_exp_ℝ,
      smul_eq_mul,Complex.ofReal_exp,Complex.ofReal_mul,flowCoordinate,dite_eq_left hw]
  let v : {u : InfinitePlace K // u.IsComplex} := ⟨w,InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
  let e : V →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) v).comp (RingHom.snd _ _)
  have he : Continuous e := (continuous_apply v).comp continuous_snd
  have hu := (congrArg e h).trans (map_exp e he _)
  change extensionEmbedding w (x w) = exp (r • z.2 v) at hu
  change extensionEmbedding w (x w) = _
  rw [hu,← Complex.exp_eq_exp_ℂ,Complex.real_smul,flowCoordinate,dite_eq_right hw]

omit [NumberField K] in
theorem flowCoordinate_radial (v w : InfinitePlace K) :
    flowCoordinate (InfinityType.radial v) w = if w = v then 1 else 0 := by
  by_cases he : w = v
  · subst w
    by_cases hv : v.IsReal <;> simp [flowCoordinate,InfinityType.radial,hv]
  by_cases hw : w.IsReal <;> by_cases hv : v.IsReal <;>
    simp [flowCoordinate,InfinityType.radial,hw,hv,he,Subtype.ext_iff]

omit [NumberField K] in
theorem flowCoordinate_rotation (v : InfinitePlace K) (hv : v.IsComplex) (w : InfinitePlace K) :
    flowCoordinate (InfinityType.rotation v hv) w = if w = v then Complex.I else 0 := by
  by_cases he : w = v
  · subst w
    simp [flowCoordinate,InfinityType.rotation,InfinitePlace.not_isReal_iff_isComplex.mpr hv]
  by_cases hw : w.IsReal <;>
    simp [flowCoordinate,InfinityType.rotation,hw,he]

theorem flow_local (z : V) (r : ℝ) (v : InfinitePlace K)
    (hz : ∀ w, w ≠ v → flowCoordinate z w = 0) :
    ∃ u : v.Completionˣ, extensionEmbedding v u.val = Complex.exp (r * flowCoordinate z v) ∧
      (flowUnit z r).val = IdeleGroup.ofCompletion (𝓞 K) K v u := by
  let x := (flowUnit z r).val
  let u : v.Completionˣ := Units.map
    ((Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) v).comp
      (RingHom.fst _ _)).toMonoidHom x
  refine ⟨u,flow_at z r v,Units.ext (Prod.ext ?_ rfl)⟩
  funext w
  change (flowUnit z r).val.val.1 w =
    Pi.mulSingle (M := fun w : InfinitePlace K => w.Completion) v u.val w
  by_cases hw : w = v
  · subst w
    rw [Pi.mulSingle_eq_same]
    rfl
  rw [Pi.mulSingle_eq_of_ne hw]
  apply (extensionEmbedding w).injective
  rw [flow_at,hz w hw,mul_zero,Complex.exp_zero,map_one]

end SarnakK.Hecke
