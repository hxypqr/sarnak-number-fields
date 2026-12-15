module

public import Mathlib

/-!
# Absolutely convergent expansions on compact abelian groups

Separation by the indicated characters is explicit. The density argument
adapts the monomial algebra in Mathlib.Analysis.Fourier.AddCircle
(Heather Macbeth, David Loeffler, Apache-2.0). We only use the embedding
of continuous functions into L², so we need no regularity assumption on
the probability Haar measure or countability assumption on the dual.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CompactFourier
open MeasureTheory Algebra Submodule Set
open scoped Classical ComplexConjugate

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

def wave (χ : G →ₜ* Circle) : C(G, ℂ) :=
  ⟨fun x => (χ x : ℂ), continuous_subtype_val.comp χ.continuous⟩

theorem wave_inv (χ : G →ₜ* Circle) (x : G) :
    wave χ⁻¹ x = conj (wave χ x) :=
  Circle.coe_inv_eq_conj (χ x)

theorem wave_mul (χ ψ : G →ₜ* Circle) (x : G) :
    wave (χ * ψ) x = wave χ x * wave ψ x := rfl

private def waves (G : Type*) [CommGroup G] [TopologicalSpace G] :
    StarSubalgebra ℂ C(G, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range wave)
  star_mem' := by
    change Algebra.adjoin ℂ (range (wave (G := G))) ≤
      star (Algebra.adjoin ℂ (range (wave (G := G))))
    refine adjoin_le ?_
    rintro - ⟨χ,rfl⟩
    exact subset_adjoin ⟨χ⁻¹, ContinuousMap.ext (wave_inv χ)⟩

private theorem waves_span :
    (waves G).toSubalgebra.toSubmodule = span ℂ (range (wave (G := G))) := by
  apply adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨1,rfl⟩ ?_ hx
  rintro - - - - ⟨χ,rfl⟩ ⟨ψ,rfl⟩
  exact ⟨χ * ψ,rfl⟩

variable [CompactSpace G]

set_option backward.isDefEq.respectTransparency.types false in
theorem dense_waves (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y) :
    (span ℂ (range (wave (G := G)))).topologicalClosure = ⊤ := by
  have hs : (waves G).SeparatesPoints := by
    intro x y hxy
    obtain ⟨χ,hχ⟩ := sep x y hxy
    refine ⟨_, ⟨wave χ, subset_adjoin ⟨χ,rfl⟩,rfl⟩, ?_⟩
    exact fun h => hχ (Circle.coe_injective h)
  rw [← waves_span]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (waves G) hs)

theorem wave_norm (χ : G →ₜ* Circle) : ‖wave χ‖ = 1 := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  have h : ∀ x, ‖wave χ x‖ = 1 := fun x => Circle.norm_coe (χ x)
  simp_rw [h]
  exact ciSup_const

variable [MeasurableSpace G] (μ : Measure G)

def coeff (f : C(G, ℂ)) (χ : G →ₜ* Circle) : ℂ :=
  ∫ x, conj (χ x : ℂ) * f x ∂μ

variable [BorelSpace G] [IsProbabilityMeasure μ]

private def pairing (g : C(G, ℂ)) : C(G, ℂ) →L[ℂ] ℂ :=
  (innerSL ℂ (ContinuousMap.toLp 2 μ ℂ g)).comp (ContinuousMap.toLp 2 μ ℂ)

private theorem pairing_wave (χ : G →ₜ* Circle) (f : C(G, ℂ)) :
    pairing μ (wave χ) f = coeff μ f χ := by
  rw [pairing, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousMap.inner_toLp, coeff]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

variable [μ.IsHaarMeasure]

theorem eq_zero_of_coeff_eq_zero
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (f : C(G, ℂ)) (h : ∀ χ, coeff μ f χ = 0) : f = 0 := by
  have hs : span ℂ (range (wave (G := G))) ≤ (pairing μ f).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨χ,rfl⟩
    change pairing μ f (wave χ) = 0
    have hz := (pairing_wave μ χ f).trans (h χ)
    rw [pairing, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hz ⊢
    exact inner_eq_zero_symm.mp hz
  have hc := Submodule.topologicalClosure_minimal _ hs (pairing μ f).isClosed_ker
  rw [dense_waves sep] at hc
  have hf : pairing μ f f = 0 :=
    hc (show f ∈ (⊤ : Submodule ℂ C(G, ℂ)) from Submodule.mem_top)
  rw [pairing, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_self_eq_zero] at hf
  apply ContinuousMap.toLp_injective (E := ℂ) (p := 2) (𝕜 := ℂ) μ
  rw [map_zero, hf]

variable [IsTopologicalGroup G]

omit [CompactSpace G] in
theorem integral_wave (χ : G →ₜ* Circle) :
    (∫ x, wave χ x ∂μ) = if χ = 1 then 1 else 0 := by
  by_cases h : χ = 1
  · rw [ite_eq_left h, h]
    change (∫ _x : G, (1 : ℂ) ∂μ) = 1
    simp
  rw [ite_eq_right h]
  obtain ⟨y,hy⟩ : ∃ y, χ y ≠ 1 := by
    by_contra! hn
    exact h (DFunLike.ext _ _ hn)
  have he (x : G) : wave χ (y * x) = (χ y : ℂ) * wave χ x := by
    change (χ (y * x) : ℂ) = (χ y : ℂ) * (χ x : ℂ)
    rw [map_mul, Circle.coe_mul]
  have ht := integral_mul_left_eq_self (μ := μ) (wave χ) y
  simp_rw [he, integral_const_mul] at ht
  by_contra hn
  exact hy (Circle.coe_eq_one.mp (mul_right_cancel₀ hn (ht.trans (one_mul _).symm)))

omit [CompactSpace G] in
theorem coeff_wave (χ ψ : G →ₜ* Circle) :
    coeff μ (wave ψ) χ = if ψ = χ then 1 else 0 := by
  have he (x : G) : conj (χ x : ℂ) * wave ψ x = wave (ψ * χ⁻¹) x := by
    rw [wave_mul, wave_inv]
    exact mul_comm _ _
  unfold coeff
  simp_rw [he, integral_wave, mul_inv_eq_one]

theorem uniform_inversion
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (f : C(G, ℂ)) (h : Summable (coeff μ f)) :
    HasSum (fun χ => coeff μ f χ • wave χ) f := by
  have hs : Summable (fun χ => coeff μ f χ • wave χ) := by
    apply Summable.of_norm
    simp_rw [norm_smul, wave_norm, mul_one]
    exact h.norm
  obtain ⟨s,hs⟩ := hs
  have he : s - f = 0 := by
    apply eq_zero_of_coeff_eq_zero μ sep
    intro χ
    rw [← pairing_wave, map_sub, pairing_wave μ χ f, sub_eq_zero]
    have hi := (pairing μ (wave χ)).hasSum hs
    let F (ψ : G →ₜ* Circle) := pairing μ (wave χ) (coeff μ f ψ • wave ψ)
    have hz (ψ) (hne : ψ ≠ χ) : F ψ = 0 := by
      simp only [F, map_smul, pairing_wave, coeff_wave, ite_eq_right hne, smul_zero]
    have hd : F χ = coeff μ f χ := by
      simp only [F, map_smul, pairing_wave, coeff_wave, ite_true, smul_eq_mul, mul_one]
    exact (hi.unique (hasSum_single (f := F) χ hz)).trans hd
  rw [sub_eq_zero.mp he] at hs
  exact hs

theorem inversion
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (f : C(G, ℂ)) (h : Summable (coeff μ f)) (x : G) :
    HasSum (fun χ : G →ₜ* Circle => coeff μ f χ * (χ x : ℂ)) (f x) := by
  exact (ContinuousMap.evalCLM ℂ x).hasSum (uniform_inversion μ sep f h)

end SarnakK.CompactFourier
