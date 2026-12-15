module

public import SarnakK.LocalExtension
public import SarnakK.IdeleOpen

/-!
# The open subgroup of idèles integral and invertible at every finite place

The infinite components are unrestricted. For a prime ideal generated
by an integer x, dividing a local uniformizer idèle by the diagonal x
gives a representative in this subgroup.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

def placeUnit (v : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup (𝓞 K) K →* (v.adicCompletion K)ˣ where
  toFun a := ⟨a.val.2 v, a.inv.2 v,
    congrArg (fun x : AdeleRing (𝓞 K) K => x.2 v) a.val_inv,
    congrArg (fun x : AdeleRing (𝓞 K) K => x.2 v) a.inv_val⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

def finiteUnits (K : Type) [Field K] [NumberField K] : Subgroup (IdeleGroup (𝓞 K) K) where
  carrier := {a | ∀ v : HeightOneSpectrum (𝓞 K), Valued.v (a.val.2 v) = 1}
  one_mem' := by
    intro v
    change Valued.v (1 : v.adicCompletion K) = 1
    rw [map_one]
  mul_mem' := by
    intro a b ha hb v
    change Valued.v (a.val.2 v * b.val.2 v) = 1
    rw [map_mul,ha v,hb v,one_mul]
  inv_mem' := by
    intro a ha v
    change Valued.v (placeUnit v (a⁻¹) : v.adicCompletion K) = 1
    have hv : Valued.v (placeUnit v a : v.adicCompletion K) = 1 := ha v
    rw [map_inv,Units.val_inv_eq_inv_val,map_inv₀,hv,inv_one]

theorem div_mem_finiteUnits (a b : IdeleGroup (𝓞 K) K)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), Valued.v (a.val.2 v) = Valued.v (b.val.2 v)) :
    a / b ∈ finiteUnits K := by
  intro v
  change Valued.v (placeUnit v (a / b) : v.adicCompletion K) = 1
  have hv : Valued.v (placeUnit v a : v.adicCompletion K) =
      Valued.v (placeUnit v b : v.adicCompletion K) := h v
  rw [map_div,Units.val_div_eq_div_val,Valuation.map_div,hv]
  exact div_self ((Valuation.ne_zero_iff _).mpr (placeUnit v b).ne_zero)

theorem place_diagonal (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    Valued.v ((IdeleGroup.unitEmbedding (𝓞 K) K x).val.2 v) = v.valuation K (x : K) := by
  change Valued.v ((x : K) : v.adicCompletion K) = _
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (x : K)

theorem global_unit_of_finiteUnits (x : Kˣ)
    (h : IdeleGroup.unitEmbedding (𝓞 K) K x ∈ finiteUnits K) :
    ∃ e : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K).toMonoidHom e = x := by
  have hint (y : Kˣ) (hy : IdeleGroup.unitEmbedding (𝓞 K) K y ∈ finiteUnits K) :
      ∃ r : 𝓞 K, algebraMap (𝓞 K) K r = (y : K) := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) (K := K) (y : K)
    intro v
    rw [← place_diagonal]
    exact (hy v).le
  obtain ⟨r,hr⟩ := hint x h
  obtain ⟨s,hs⟩ := hint (x⁻¹) (by rw [map_inv]; exact (finiteUnits K).inv_mem h)
  have hm : r * s = 1 := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul,map_one,hr,hs]
    exact x.val_inv
  exact ⟨⟨r,s,hm,(mul_comm s r).trans hm⟩,Units.ext hr⟩

/-- The compatibility condition for extension is tested just on global units. -/
theorem extend_finiteUnits (χ : finiteUnits K →ₜ* Circle)
    (hk : ∀ u : finiteUnits K, ∀ e : (𝓞 K)ˣ, (u : IdeleGroup (𝓞 K) K) =
      IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom e) →
      χ u = 1) :
    ∃ ψ : HeckeCharacter K, ∀ u : finiteUnits K,
      ψ (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K) u) = χ u := by
  refine extend_idele (finiteUnits K) (idele_units_open K) χ ?_
  rintro u ⟨x,hx⟩
  have hm : IdeleGroup.unitEmbedding (𝓞 K) K x ∈ finiteUnits K := by
    rw [hx]
    exact u.property
  obtain ⟨e,he⟩ := global_unit_of_finiteUnits x hm
  exact hk u e (by rw [he]; exact hx.symm)

theorem local_mem_finiteUnits (v : HeightOneSpectrum (𝓞 K)) (z : (v.adicCompletion K)ˣ)
    (hz : z ∈ (v.adicCompletionIntegers K).units) :
    IdeleGroup.ofAdicCompletion (𝓞 K) K v z ∈ finiteUnits K := by
  let := Classical.decEq (HeightOneSpectrum (𝓞 K))
  intro w
  change Valued.v (Pi.mulSingle (M := fun t : HeightOneSpectrum (𝓞 K) => t.adicCompletion K)
    v (z : v.adicCompletion K) w) = 1
  by_cases hw : w = v
  · subst w
    rw [Pi.mulSingle_eq_same]
    exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hz
  · rw [Pi.mulSingle_eq_of_ne hw,map_one]

def diagonalInteger (x : 𝓞 K) (hx : x ≠ 0) : IdeleGroup (𝓞 K) K :=
  IdeleGroup.unitEmbedding (𝓞 K) K (Units.mk0 (x : K) (RingOfIntegers.coe_ne_zero_iff.mpr hx))

theorem place_diagonalInteger (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (hx : x ≠ 0) :
    Valued.v ((diagonalInteger x hx).val.2 v) = v.intValuation x := by
  rw [diagonalInteger,place_diagonal]
  exact v.valuation_of_algebraMap (K := K) x

theorem prime_correction (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (hx : x ≠ 0)
    (hp : v.asIdeal = Ideal.span {x}) (a : (v.adicCompletion K)ˣ)
    (ha : Valued.v (a : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    IdeleGroup.ofAdicCompletion (𝓞 K) K v a / diagonalInteger x hx ∈ finiteUnits K := by
  let := Classical.decEq (HeightOneSpectrum (𝓞 K))
  apply div_mem_finiteUnits
  intro w
  rw [place_diagonalInteger]
  change Valued.v (Pi.mulSingle (M := fun t : HeightOneSpectrum (𝓞 K) => t.adicCompletion K)
    v (a : v.adicCompletion K) w) = w.intValuation x
  by_cases hw : w = v
  · subst w
    rw [Pi.mulSingle_eq_same,ha,v.intValuation_singleton hx hp]
  · rw [Pi.mulSingle_eq_of_ne hw,map_one]
    apply Eq.symm
    apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
    intro hm
    have hl : v.asIdeal ≤ w.asIdeal := by
      rw [hp]
      exact (Ideal.span_singleton_le_iff_mem _).mpr hm
    exact hw (HeightOneSpectrum.ext_iff.mpr
      ((v.isPrime.isMaximal_of_ne_bot v.ne_bot).eq_of_le w.isPrime.ne_top hl).symm)

theorem primeValue_generator (χ : finiteUnits K →ₜ* Circle)
    (ψ : HeckeCharacter K) (he : ∀ u : finiteUnits K,
      ψ (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K) u) = χ u)
    (v : HeightOneSpectrum (𝓞 K))
    (hu : ∀ z, ∀ hz : z ∈ (v.adicCompletionIntegers K).units,
      χ ⟨_,local_mem_finiteUnits v z hz⟩ = 1)
    (x : 𝓞 K) (hx : x ≠ 0) (hp : v.asIdeal = Ideal.span {x}) (a : (v.adicCompletion K)ˣ)
    (ha : Valued.v (a : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    primeValue ψ v = (χ ⟨_,prime_correction v x hx hp a ha⟩ : ℂ) := by
  refine primeValue_of_extension χ ψ he v
    (fun z hz => ⟨⟨_,local_mem_finiteUnits v z hz⟩,rfl,hu z hz⟩) a ha
    ⟨_,prime_correction v x hx hp a ha⟩ ?_
  change IdeleGroup.ofAdicCompletion (𝓞 K) K v a /
    (IdeleGroup.ofAdicCompletion (𝓞 K) K v a / diagonalInteger x hx) ∈ _
  rw [div_div_cancel]
  exact ⟨Units.mk0 (x : K) (RingOfIntegers.coe_ne_zero_iff.mpr hx),rfl⟩

end SarnakK.Hecke
