module

public import SarnakK.IdealClass

/-!
# Unramified twists from an idèle class map

The map to the ideal class group is an explicit input. An open kernel
gives continuity of each pullback. Local units leave the ramification
test unchanged, so the Euler coefficient identity includes ramified
places, where both coefficients vanish.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain Filter Topology Metric
open scoped Classical

structure ClassMap (K : Type) [Field K] [NumberField K] where
  toClass : IdeleClassGroup (𝓞 K) K →* ClassGroup (𝓞 K)
  open_ker : IsOpen (toClass.ker : Set (IdeleClassGroup (𝓞 K) K))
  unit : ∀ v : HeightOneSpectrum (𝓞 K), ∀ u ∈ (v.adicCompletionIntegers K).units,
    toClass (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1
  uniformizer : ∀ v : HeightOneSpectrum (𝓞 K), ∀ a : (v.adicCompletion K)ˣ,
    Valued.v (a : v.adicCompletion K) = WithZero.exp (-1 : ℤ) →
    toClass (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v a) = primeClass K v

namespace ClassMap
variable {K : Type} [Field K] [NumberField K] (C : ClassMap K)

def asCircle {G : Type} [CommGroup G] [Fintype G]
    (ψ : AddChar (Additive G) ℂ) : G →* Circle where
  toFun x := ⟨ψ (Additive.ofMul x), mem_sphere_zero_iff_norm.mpr (ψ.norm_apply (Additive.ofMul x))⟩
  map_one' := by
    apply Circle.ext
    exact ψ.map_zero_eq_one
  map_mul' x y := by
    apply Circle.ext
    exact ψ.map_add_eq_mul (Additive.ofMul x) (Additive.ofMul y)

def pull (C : ClassMap K) (ψ : AddChar (Additive (ClassGroup (𝓞 K))) ℂ) : HeckeCharacter K := by
  let w := (asCircle ψ).comp C.toClass
  refine ⟨w, continuous_of_tendsto_nhds_one w ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [C.open_ker.mem_nhds C.toClass.ker.one_mem] with x hx
  change C.toClass x = 1 at hx
  change 1 = asCircle ψ (C.toClass x)
  rw [hx, map_one]

def twist (C : ClassMap K) (χ : HeckeCharacter K) (ψ : AddChar (Additive (ClassGroup (𝓞 K))) ℂ) :
    HeckeCharacter K := χ * C.pull ψ

variable (χ : HeckeCharacter K) (ψ : AddChar (Additive (ClassGroup (𝓞 K))) ℂ)

theorem twist_apply (x : IdeleClassGroup (𝓞 K) K) :
    (C.twist χ ψ x : ℂ) = (χ x : ℂ) * ψ (Additive.ofMul (C.toClass x)) := rfl

theorem twist_unramified_iff (p : HeightOneSpectrum (𝓞 K)) :
    IsUnramifiedAt (C.twist χ ψ) p ↔ IsUnramifiedAt χ p := by
  have hu (u) (h : u ∈ (p.adicCompletionIntegers K).units) :
      C.twist χ ψ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K p u) =
        χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K p u) := by
    apply Circle.ext
    rw [twist_apply, C.unit p u h, show Additive.ofMul (1 : ClassGroup (𝓞 K)) = 0 from rfl,
      ψ.map_zero_eq_one, mul_one]
  exact ⟨fun h u hm => (hu u hm).symm.trans (h u hm),
    fun h u hm => (hu u hm).trans (h u hm)⟩

theorem twist_value (p : HeightOneSpectrum (𝓞 K)) :
    primeValue (C.twist χ ψ) p = primeValue χ p * ψ (Additive.ofMul (primeClass K p)) := by
  unfold primeValue
  split
  next h =>
    split
    next =>
      rw [twist_apply, C.uniformizer p _ (Classical.choose_spec h.2)]
    next hn => exact (hn ⟨(C.twist_unramified_iff χ ψ p).mp h.1, h.2⟩).elim
  next hn =>
    split
    next h => exact (hn ⟨(C.twist_unramified_iff χ ψ p).mpr h.1, h.2⟩).elim
    next => exact (zero_mul _).symm

end ClassMap
end SarnakK.Hecke
