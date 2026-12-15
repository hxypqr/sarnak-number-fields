module

public import SarnakK.ArchExtension
public import SarnakK.RayUnits
public import SarnakK.RayLift

/-!
# Realization of compatible finite and angular characters

On the open subgroup take the product of the inverse finite character
and the inverse archimedean pullback. The unit condition kills the
intersection with principal idèles. A correction by the diagonal
generator computes the resulting coefficient away from the modulus.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}

/-- On the ray subgroup the value is entirely archimedean. -/
def MatchesRay (b : ℕ) (φ : mixedEmbedding.mixedSpace K → ℂ) (ψ : HeckeCharacter K) : Prop :=
  ∀ u ∈ rayKernel K b,
    (ψ (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K) u) : ℂ) =
      (φ (Angular.projection K u))⁻¹

theorem realize_character (hb : 0 < b) (η : MulChar (labelRing K b) ℂ)
    (φ : mixedEmbedding.mixedSpace K → ℂ) (hφ : Angular φ)
    (hcompat : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * φ (arch K e.val) = 1) :
    ∃ ψ : HeckeCharacter K, MatchesRay b φ ψ ∧
      (∀ v : HeightOneSpectrum (𝓞 K), (b : 𝓞 K) ∉ v.asIdeal → IsUnramifiedAt ψ v) ∧
      ∀ x : 𝓞 K, x ≠ 0 → IsUnit (reduceLabel K b x) →
        coeff ψ (Ideal.span {x}) = η (reduceLabel K b x) * φ (arch K x) := by
  obtain ⟨F,hker,hF⟩ := finite_character hb η
  have h : ReadsResidue η F := hF
  let χ : finiteUnits K →ₜ* Circle := F⁻¹ * hφ.pull
  have hk (u : finiteUnits K) (e : (𝓞 K)ˣ)
      (he : u.val = IdeleGroup.unitEmbedding (𝓞 K) K
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom e)) : χ u = 1 := by
    apply Circle.ext
    change (F u : ℂ)⁻¹ * (hφ.pull u : ℂ) = 1
    rw [h.at_unit u e he,hφ.pull_global u e he,mul_comm,← mul_inv_rev,hcompat e,inv_one]
  obtain ⟨ψ,he⟩ := extend_finiteUnits χ hk
  have unram (v : HeightOneSpectrum (𝓞 K)) (hv : (b : 𝓞 K) ∉ v.asIdeal) :
      IsUnramifiedAt ψ v := by
    intro z hz
    let u : finiteUnits K := ⟨_,local_mem_finiteUnits v z hz⟩
    refine (he u).trans ?_
    change (F u)⁻¹ * hφ.pull u = 1
    have hf : F u = 1 := h.local_trivial v hv z hz
    have ha : hφ.pull u = 1 := hφ.pull_local v z hz
    rw [hf,ha,inv_one,one_mul]
  refine ⟨ψ,?_,unram,?_⟩
  · intro u hu
    rw [he u]
    change (((F u)⁻¹ * hφ.pull u : Circle) : ℂ) = _
    rw [hker u hu,inv_one,one_mul,hφ.pull_apply]
  intro x hx hu
  obtain ⟨u,harch,hfin,hval⟩ := coeff_generator χ ψ he x hx
    (fun v hmem => unram v (fun hv => avoids_modulus hu v hv hmem))
  rw [hval]
  change (F u : ℂ)⁻¹ * (hφ.pull u : ℂ) = _
  rw [h.correction u x hx hu hfin,hφ.pull_generator u x hx harch]

theorem realize_principal_data (hb : 0 < b) (η : MulChar (labelRing K b) ℂ)
    (φ : mixedEmbedding.mixedSpace K → ℂ) (hφ : Angular φ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ p : 𝓞 K, p ≠ 0 → φ (r • arch K p) = φ (arch K p))
    (hcompat : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * φ (arch K e.val) = 1) :
    ∃ ψ : HeckeCharacter K, ∃ P : PrincipalData ψ b, P.residue = η ∧ P.angular = φ ∧
      MatchesRay b φ ψ ∧ ∀ v : HeightOneSpectrum (𝓞 K), (b : 𝓞 K) ∉ v.asIdeal → IsUnramifiedAt ψ v := by
  obtain ⟨ψ,hr,hu,he⟩ := realize_character hb η φ hφ hcompat
  exact ⟨ψ,⟨hb,η,φ,hφ.one,hhom,hφ.cont,he⟩,rfl,rfl,hr,hu⟩

end SarnakK.Hecke
