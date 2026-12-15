module

public import SarnakK.PrincipalExtension
public import SarnakK.ResidueRays

/-!
# The archimedean character on the subgroup of finite units

The chosen representative of a principal ideal contains the inverse
of its generator at infinity. We therefore pull back the inverse of
the given character. No continuity or multiplicativity on the zero
locus of the mixed norm is required.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain Metric
open NumberField.InfinitePlace.Completion
open SarnakK.Frequency

variable {K : Type} [Field K] [NumberField K]

structure Angular (φ : mixedEmbedding.mixedSpace K → ℂ) : Prop where
  one : φ 1 = 1
  mul : ∀ x y, mixedEmbedding.norm x ≠ 0 → mixedEmbedding.norm y ≠ 0 → φ (x * y) = φ x * φ y
  unit : ∀ x, mixedEmbedding.norm x ≠ 0 → ‖φ x‖ = 1
  cont : ∀ x, mixedEmbedding.norm x ≠ 0 → ContinuousAt φ x

namespace Angular

def projection (K : Type) [Field K] [NumberField K] :
    finiteUnits K →* mixedEmbedding.mixedSpace K where
  toFun u := InfiniteAdeleRing.ringEquiv_mixedSpace K u.val.val.1
  map_one' := map_one (InfiniteAdeleRing.ringEquiv_mixedSpace K)
  map_mul' u v := map_mul (InfiniteAdeleRing.ringEquiv_mixedSpace K) u.val.val.1 v.val.val.1

theorem projection_nonzero (u : finiteUnits K) : mixedEmbedding.norm (projection K u) ≠ 0 := by
  have hm : mixedEmbedding.norm (projection K u * projection K (u⁻¹)) = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one, map_one]
  intro hz
  rw [map_mul, hz, zero_mul] at hm
  exact zero_ne_one hm

set_option backward.isDefEq.respectTransparency false in
theorem projection_continuous (K : Type) [Field K] [NumberField K] :
    Continuous (projection K) := by
  have hc : Continuous (fun x : InfiniteAdeleRing K => InfiniteAdeleRing.ringEquiv_mixedSpace K x) := by
    simp_rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    refine Continuous.prodMk (continuous_pi fun v => ?_) (continuous_pi fun v => ?_)
    · have hv : Continuous (fun x : InfiniteAdeleRing K => x v.val) := continuous_apply v.val
      exact (isometry_extensionEmbeddingOfIsReal v.property).continuous.comp hv
    · have hv : Continuous (fun x : InfiniteAdeleRing K => x v.val) := continuous_apply v.val
      exact (isometry_extensionEmbedding v.val).continuous.comp hv
  have hf : Continuous (fun a : AdeleRing (𝓞 K) K => a.1) := continuous_fst
  have hu : Continuous (fun u : IdeleGroup (𝓞 K) K => u.val) := Units.continuous_val
  have hs : Continuous (fun u : finiteUnits K => u.val) := continuous_subtype_val
  exact hc.comp (hf.comp (hu.comp hs))

variable {φ : mixedEmbedding.mixedSpace K → ℂ}

set_option backward.isDefEq.respectTransparency false in
def forward (hφ : Angular φ) : finiteUnits K →ₜ* Circle where
  toFun u := ⟨φ (projection K u), mem_sphere_zero_iff_norm.mpr (hφ.unit _ (projection_nonzero u))⟩
  map_one' := by
    apply Circle.ext
    change φ (projection K 1) = 1
    rw [map_one, hφ.one]
  map_mul' u v := by
    apply Circle.ext
    change φ (projection K (u*v)) = φ (projection K u) * φ (projection K v)
    rw [map_mul, hφ.mul _ _ (projection_nonzero u) (projection_nonzero v)]
  continuous_toFun := by
    have hc : Continuous (fun u : finiteUnits K => φ (projection K u)) :=
      continuous_iff_continuousAt.mpr fun u =>
        (hφ.cont _ (projection_nonzero u)).comp u (projection_continuous K).continuousAt
    exact hc.subtype_mk _

def pull (hφ : Angular φ) : finiteUnits K →ₜ* Circle := hφ.forward⁻¹

variable (hφ : Angular φ)

theorem pull_apply (u : finiteUnits K) :
    (hφ.pull u : ℂ) = (φ (projection K u))⁻¹ := rfl

theorem pull_generator (u : finiteUnits K) (x : 𝓞 K) (hx : x ≠ 0)
    (hu : (u.val * diagonalInteger x hx).val.1 = 1) :
    (hφ.pull u : ℂ) = φ (arch K x) := by
  have hm : projection K u * arch K x = 1 := by
    change InfiniteAdeleRing.ringEquiv_mixedSpace K u.val.val.1 *
      mixedEmbedding K (algebraMap (𝓞 K) K x) = 1
    rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, ← map_mul]
    change InfiniteAdeleRing.ringEquiv_mixedSpace K (u.val * diagonalInteger x hx).val.1 = 1
    rw [hu, map_one]
  have he : projection K (u⁻¹) = arch K x := by
    calc
      _ = projection K (u⁻¹) * (projection K u * arch K x) := by rw [hm, mul_one]
      _ = arch K x := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  change (((hφ.forward u)⁻¹ : Circle) : ℂ) = _
  rw [← map_inv]
  change φ (projection K (u⁻¹)) = _
  rw [he]

theorem pull_global (u : finiteUnits K) (e : (𝓞 K)ˣ)
    (he : u.val = IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom e)) :
    (hφ.pull u : ℂ) = (φ (arch K (e : 𝓞 K)))⁻¹ := by
  have hm : projection K u = arch K (e : 𝓞 K) := by
    change InfiniteAdeleRing.ringEquiv_mixedSpace K u.val.val.1 = _
    rw [he]
    exact (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K
      (x := algebraMap (𝓞 K) K (e : 𝓞 K))).symm
  rw [pull_apply, hm]

theorem pull_local (v : HeightOneSpectrum (𝓞 K)) (z : (v.adicCompletion K)ˣ)
    (hz : z ∈ (v.adicCompletionIntegers K).units) :
    hφ.pull ⟨_,local_mem_finiteUnits v z hz⟩ = 1 := by
  have hm : projection K ⟨_,local_mem_finiteUnits v z hz⟩ = 1 :=
    map_one (InfiniteAdeleRing.ringEquiv_mixedSpace K)
  apply Circle.ext
  rw [pull_apply, hm, hφ.one, inv_one, Circle.coe_one]

end Angular
end SarnakK.Hecke
