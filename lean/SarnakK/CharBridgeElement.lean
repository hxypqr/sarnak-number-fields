module

public import SarnakK.CharBridgeRay
public import SarnakK.ShiftedExpansion

/-! # Liouville-weighted sums over generators of arbitrary principal ideals -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

def normOsc (t x : ℝ) : ℂ := (x : ℂ) ^ ((t : ℂ) * Complex.I)

def twistNorm (t : ℝ) (f : ℝ → ℂ) (x : ℝ) := normOsc t x * f x

def elementWeight (C : 𝓞 K → ℂ) (σ : ↥(normOne K) →ₜ* Circle)
    (t : ℝ) (W : C(V, ℂ)) (Q : ℝ) (x : 𝓞 K) : ℂ :=
  (weight .liouville x : ℂ) * C x * (σ (direction (arch K x)) : ℂ) *
    normOsc t ((Ideal.absNorm (Ideal.span {x}) : ℝ) / Q ^ Module.finrank ℚ K) *
    W (Q⁻¹ • arch K x)

theorem element_finite_support (W : C(V, ℂ)) (hW : HasCompactSupport W) {Q : ℝ} (hQ : 0 < Q) :
    Set.Finite {x : 𝓞 K | W (Q⁻¹ • arch K x) ≠ 0} := by
  have hi : Function.Injective (arch K) := fun _ _ h =>
    IsFractionRing.injective (𝓞 K) K (mixedEmbedding_injective K h)
  have hc : IsCompact (tsupport W) := hW
  have hs := hc.image (show Continuous (fun x : V => Q • x) from
    (continuous_const (y := Q)).smul (show Continuous (fun v : V => v) from continuous_id))
  have hf := ZSpan.setFinite_inter (mixedEmbedding.latticeBasis K)
    (IsCompact.isBounded (α := V) hs)
  refine (Set.Finite.preimage hi.injOn hf).subset ?_
  intro x hx
  refine ⟨⟨Q⁻¹ • arch K x,subset_tsupport W hx,smul_inv_smul₀ hQ.ne' _⟩,?_⟩
  exact (mixedEmbedding.mem_span_latticeBasis K).mpr ⟨x,rfl⟩

theorem elementWeight_summable (C : 𝓞 K → ℂ) (σ : ↥(normOne K) →ₜ* Circle)
    (t : ℝ) (W : C(V, ℂ)) (hW : HasCompactSupport W) {Q : ℝ} (hQ : 0 < Q) :
    Summable (elementWeight C σ t W Q) := by
  apply summable_of_hasFiniteSupport
  exact (element_finite_support W hW hQ).subset (fun x hx h => hx (by
    rw [elementWeight,h,mul_zero]))

def elementSum (g : 𝓞 K → ℂ) (J : Ideal (𝓞 K)) :=
  ∑' y : {y : 𝓞 K | Ideal.span {y} = J}, g y.val

omit [NumberField K] in
theorem elementSum_total {g : 𝓞 K → ℂ} (hg : Summable g) :
    HasSum (elementSum g) (∑' x, g x) :=
  hg.hasSum.tsum_fiberwise (fun x => Ideal.span {x})

omit [NumberField K] in
theorem elementSum_units (g : 𝓞 K → ℂ) {x : 𝓞 K} (hx : x ≠ 0) :
    elementSum g (Ideal.span {x}) = ∑' u : (𝓞 K)ˣ, g (x * (u : 𝓞 K)) := by
  let S := {y : 𝓞 K | Ideal.span {y} = Ideal.span {x}}
  let F : (𝓞 K)ˣ → ↥S :=
    fun u => ⟨x * (u : 𝓞 K),Ideal.span_singleton_mul_right_unit u.isUnit x⟩
  have hi : Function.Injective F := by
    intro u v he
    exact Units.ext (mul_left_cancel₀ hx (congrArg Subtype.val he))
  have hs : Function.Surjective F := by
    rintro ⟨y,hy⟩
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
      (show Ideal.span {x} = Ideal.span {y} from hy.symm)
    exact ⟨u,Subtype.ext hu⟩
  exact ((Equiv.ofBijective F ⟨hi,hs⟩).tsum_eq (fun y => g y.val)).symm

omit [NumberField K] in
theorem elementSum_zero {g : 𝓞 K → ℂ} (hg : g 0 = 0) {J : Ideal (𝓞 K)}
    (h : ¬ (J.IsPrincipal ∧ J ≠ ⊥)) : elementSum g J = 0 := by
  suffices hz : ∀ y : {y : 𝓞 K | Ideal.span {y} = J}, g y.val = 0 by simp [elementSum,hz]
  rintro ⟨y,hy⟩
  change Ideal.span {y} = J at hy
  by_cases hn : y = 0
  · change g y = 0
    rw [hn,hg]
  · subst J
    exact (h ⟨by rw [Submodule.isPrincipal_iff]; exact ⟨y,rfl⟩,
      mt Ideal.span_singleton_eq_bot.mp hn⟩).elim

theorem direction_mul_unit {x : 𝓞 K} (hx : x ≠ 0) (e : (𝓞 K)ˣ) :
    direction (arch K (x * e.val)) = direction (arch K x) * normUnits K e := by
  have he : mixedEmbedding.norm (normUnits K e).val.val = 1 := (normUnits K e).property
  rw [map_mul (arch K),← normUnits_val K e,
    direction_mul (arch_norm_ne hx) (ne_of_eq_of_ne he one_ne_zero),direction_normOne]

theorem element_radial (W : C(V, ℂ)) {Q : ℝ} (hQ : 0 < Q)
    {x : 𝓞 K} (hx : x ≠ 0) (e : (𝓞 K)ˣ) :
    radialSlice W ((Ideal.absNorm (Ideal.span {x}) : ℝ) / Q ^ Module.finrank ℚ K)
      (direction (arch K x) * normUnits K e) =
      W (Q⁻¹ • arch K (x * e.val)) := by
  have h := radialSlice_ideal W hQ _ (mul_ne_zero hx e.ne_zero)
  rw [Ideal.span_singleton_mul_right_unit e.isUnit,direction_mul_unit hx] at h
  exact h

end SarnakK.Hecke
