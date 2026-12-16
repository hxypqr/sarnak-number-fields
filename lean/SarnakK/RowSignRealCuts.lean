module

public import SarnakK.RowSignProjection
public import SarnakK.SignBridgeBroadcast

/-!
# The real projection preserves cut approximations and polynomial code counts
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {S : Set (𝓞 K → ℂ)} {k l N : ℕ} {t : ℝ} {P : Finset (𝓞 K)}

omit [NumberField K] in
theorem real_cut_word {f : 𝓞 K → ℂ} (hf : CutWord S k f) :
    CutWord (realParts S) k (realWord _ f) := by
  obtain ⟨g,hg,q,h⟩ := hf
  refine ⟨realWord _ g,⟨g,hg,fun _ => rfl⟩,q,fun x => ?_⟩
  change ((f x).re : ℂ) = _
  rw [h]
  split
  · rfl
  · simp

omit [NumberField K] in
theorem lift_real_cut {f : 𝓞 K → ℂ} (hf : CutWord (realParts S) k f) :
    ∃ g, CutWord S k g ∧ realWord _ g = f := by
  obtain ⟨u,⟨v,hv,hu⟩,q,h⟩ := hf
  refine ⟨fun x => if ∀ i, cutAt (q i) x then v x else 0,⟨v,hv,q,fun _ => rfl⟩,?_⟩
  funext x
  rw [h]
  change (((if ∀ i, cutAt (q i) x then v x else 0).re) : ℂ) = _
  split
  · exact (hu _).symm
  · simp

theorem real_cut_approximation (h : CutApproximation e S k l P N t) :
    CutApproximation e (realParts S) k l P N t := by
  refine directional_real h ?_ ?_
  · rintro d r _ ⟨f,hf,rfl⟩
    obtain ⟨g,hg,rfl⟩ := lift_real_cut hf
    exact ⟨_,⟨g,hg,rfl⟩,rfl⟩
  · rintro w ⟨f,hf,hw⟩
    refine ⟨_,real_cut_word hf,fun v => ?_⟩
    change ((w v).re : ℂ) = _
    rw [hw]
    rfl

omit [NumberField K] in
theorem real_word_unit (hu : ∀ g ∈ S, ∀ x, ‖g x‖ ≤ 1) :
    ∀ f ∈ realParts S, ∀ x, ‖f x‖ ≤ 1 := by
  rintro f ⟨g,hg,h⟩ x
  rw [h,Complex.norm_real,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (hu g hg x)

theorem real_cube_codes (h : CubeCodes e S k) (hu : ∀ g ∈ S, ∀ x, ‖g x‖ ≤ 1) :
    CubeCodes e (realParts S) k := by
  filter_upwards [h] with H hh
  obtain ⟨J,hJ,hsize,w,hw⟩ := hh
  have hm (j : J) : realWord _ (w j).val ∈ realParts S :=
    ⟨_,(w j).property.1,fun _ => rfl⟩
  refine ⟨J,hJ,hsize,fun j => ⟨_,hm j,real_word_unit hu _ (hm j)⟩,?_⟩
  rintro ⟨f,⟨g,hg,hf⟩,_⟩
  obtain ⟨j,hj⟩ := hw ⟨g,hg,hu g hg⟩
  refine ⟨j,fun x hx => ?_⟩
  change ‖f x - realWord _ (w j).val x‖ ≤ _
  rw [hf]
  exact (realWord_distance g (w j).val x).trans (hj x hx)

theorem real_cut_model (model : CutModel e S) (hone : (1 : 𝓞 K → ℂ) ∈ S) :
    CutModel e (realParts S) := by
  obtain ⟨m,hc⟩ := model.codes
  refine ⟨realParts_stable model.affine,real_word_unit model.unit,?_,⟨m,real_cube_codes hc model.unit⟩⟩
  exact ⟨1,⟨1,hone,fun x => by simp⟩,0,by simp⟩

end SarnakK.WeightedDescent.Harmonic
