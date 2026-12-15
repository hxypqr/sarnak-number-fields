module

public import SarnakK.CircleExtension
public import SarnakK.Hecke

/-!
# Continuous extension from open subgroups of the idèles

The local prescription must agree with the trivial character on the
principal idèles in its domain. After quotienting by this intersection,
the image is open in the idèle class group. Continuity of the algebraic
extension can therefore be tested on translates of this image.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A continuous character factors through an open homomorphism into
an abelian group precisely when it kills the kernel. The homomorphism
need not be surjective. -/
theorem extend_open_map {A : Type} [CommGroup A] [TopologicalSpace A]
    (i : A →* G) (hi : IsOpenMap i) (χ : A →ₜ* Circle)
    (hk : ∀ a, i a = 1 → χ a = 1) :
    ∃ ψ : G →ₜ* Circle, ∀ a, ψ (i a) = χ a := by
  have hker : i.ker ≤ χ.toMonoidHom.ker := by
    intro a ha
    exact hk a ha
  obtain ⟨f,hf⟩ := extend_unitary (QuotientGroup.kerLift i)
    (QuotientGroup.kerLift_injective i) (QuotientGroup.lift i.ker χ.toMonoidHom hker)
  have he (a : A) : f (i a) = χ a := hf (a : A ⧸ i.ker)
  have hc : Continuous f := by
    refine continuous_def.mpr fun V hV => isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    change f x ∈ V at hx
    let U := (fun a : A => f x * χ a) ⁻¹' V
    have hU : IsOpen U := hV.preimage (continuous_const.mul (map_continuous χ))
    have h1 : (1 : A) ∈ U := by
      change f x * χ 1 ∈ V
      rwa [map_one, mul_one]
    have ho := isOpenMap_mul_left x _ (hi U hU)
    refine Filter.mem_of_superset (ho.mem_nhds ⟨i 1, ⟨1,h1,rfl⟩, ?_⟩) ?_
    · exact (congrArg (fun t => x * t) i.map_one).trans (mul_one x)
    · rintro _ ⟨_, ⟨a,ha,rfl⟩, rfl⟩
      change f (x * i a) ∈ V
      rw [map_mul, he]
      exact ha
  exact ⟨{ f with continuous_toFun := hc }, he⟩

theorem extend_open_subgroup (U : Subgroup G) (hU : IsOpen (U : Set G))
    (χ : U →ₜ* Circle) :
    ∃ ψ : G →ₜ* Circle, ∀ u : U, ψ (u : G) = χ u := by
  refine extend_open_map U.subtype hU.isOpenMap_subtype_val χ ?_
  intro u hu
  rw [show u = 1 from Subtype.ext hu, map_one]

/-- A character on an open subgroup of the idèles agreeing with the
principal relations gives a genuine continuous Hecke character. -/
theorem extend_idele {K : Type} [Field K] [NumberField K]
    (U : Subgroup (IdeleGroup (𝓞 K) K)) (hU : IsOpen (U : Set (IdeleGroup (𝓞 K) K)))
    (χ : U →ₜ* Circle)
    (hk : ∀ u : U, (u : IdeleGroup (𝓞 K) K) ∈ IdeleGroup.principalSubgroup (𝓞 K) K →
      χ u = 1) :
    ∃ ψ : HeckeCharacter K, ∀ u : U,
      ψ (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K) u) = χ u := by
  let P := IdeleGroup.principalSubgroup (𝓞 K) K
  have hq : IsOpenMap (QuotientGroup.mk' P) := QuotientGroup.isOpenMap_coe (N := P)
  let i : U →* IdeleClassGroup (𝓞 K) K := (QuotientGroup.mk' P).comp U.subtype
  have hi : IsOpenMap i := by
    change IsOpenMap ((QuotientGroup.mk' P) ∘ (Subtype.val : U → IdeleGroup (𝓞 K) K))
    exact hq.comp hU.isOpenMap_subtype_val
  have hk' : ∀ u : U, i u = 1 → χ u = 1 := by
    intro u hu
    exact hk u ((QuotientGroup.eq_one_iff (N := P) (u : IdeleGroup (𝓞 K) K)).mp hu)
  have hex := extend_open_map (G := IdeleClassGroup (𝓞 K) K) (A := ↥U) i hi χ hk'
  exact hex

end SarnakK.Hecke
