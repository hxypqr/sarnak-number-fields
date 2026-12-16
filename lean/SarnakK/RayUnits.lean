module

public import SarnakK.RayOpen
public import SarnakK.ResidueUnits
public import SarnakK.TorsionAction

/-!
# The finite part of a ray character

The global residue ring embeds into the product of the local residue
rings at the primes of the modulus. Injectivity suffices to extend a
unitary character to the units of this product. Its pullback to the
idèles that are units at all finite places is continuous by the open
congruence condition.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain SarnakK.ColourMatrix Filter Topology Metric

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [NumberField K] {b : ℕ}

abbrev RayPlace (K : Type) [Field K] [NumberField K] (b : ℕ) :=
  {v : HeightOneSpectrum (𝓞 K) // (b : 𝓞 K) ∈ v.asIdeal}

abbrev rayIdeal (b : ℕ) (v : HeightOneSpectrum (𝓞 K)) : Ideal (v.adicCompletionIntegers K) :=
  Ideal.span {algebraMap (𝓞 K) (v.adicCompletionIntegers K) (b : 𝓞 K)}

abbrev RayProduct (K : Type) [Field K] [NumberField K] (b : ℕ) :=
  ∀ v : RayPlace K b, (v.val.adicCompletionIntegers K) ⧸ rayIdeal b v.val

theorem rayIdeal_mem (b : ℕ) (v : HeightOneSpectrum (𝓞 K)) (a : v.adicCompletionIntegers K) :
    a ∈ rayIdeal b v ↔ Valued.v (a : v.adicCompletion K) ≤ v.intValuation (b : 𝓞 K) := by
  rw [rayIdeal,Ideal.mem_span_singleton,
    (HeightOneSpectrum.adicCompletionIntegers.integers K v).dvd_iff_le]
  change Valued.v (a : v.adicCompletion K) ≤
    Valued.v ((algebraMap (𝓞 K) K (b : 𝓞 K)) : v.adicCompletion K) ↔ _
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',HeightOneSpectrum.valuation_of_algebraMap]

def rayInteger (K : Type) [Field K] [NumberField K] (b : ℕ) : 𝓞 K →+* RayProduct K b :=
  RingHom.pi fun v : RayPlace K b =>
    (Ideal.Quotient.mk (rayIdeal b v.val)).comp (algebraMap (𝓞 K) (v.val.adicCompletionIntegers K))

theorem rayInteger_zero (K : Type) [Field K] [NumberField K] (b : ℕ)
    (x : 𝓞 K) (hx : x ∈ Ideal.span {(b : 𝓞 K)}) : rayInteger K b x = 0 := by
  funext v
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr
    (map_dvd (algebraMap (𝓞 K) (v.val.adicCompletionIntegers K)) (Ideal.mem_span_singleton.mp hx))

def rayGlobal (K : Type) [Field K] [NumberField K] (b : ℕ) :
    labelRing K b →+* RayProduct K b :=
  Ideal.Quotient.lift _ (rayInteger K b) (rayInteger_zero K b)

/-- To detect divisibility by b, divide in K and test integrality in
every completion. Away from b the denominator has valuation one. -/
theorem rayGlobal_injective (K : Type) [Field K] [NumberField K] (hb : 0 < b) :
    Function.Injective (rayGlobal K b) := by
  refine RingHom.lift_injective_of_ker_le_ideal _ (rayInteger_zero K b) ?_
  intro x hx
  have he : rayInteger K b x = 0 := RingHom.mem_ker.mp hx
  have hb0 : (b : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  let f := algebraMap (𝓞 K) K
  have h0 : f (b : 𝓞 K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb0
  have hle (v : HeightOneSpectrum (𝓞 K)) : v.intValuation x ≤ v.intValuation (b : 𝓞 K) := by
    by_cases hv : (b : 𝓞 K) ∈ v.asIdeal
    · have hm : algebraMap (𝓞 K) (v.adicCompletionIntegers K) x ∈ rayIdeal b v :=
        Ideal.Quotient.eq_zero_iff_mem.mp (congrFun he ⟨v,hv⟩)
      have hl := (rayIdeal_mem b v _).mp hm
      change Valued.v ((algebraMap (𝓞 K) K x) : v.adicCompletion K) ≤ _ at hl
      rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap] at hl
    · rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr hv]
      exact v.intValuation_le_one x
  have hq (v : HeightOneSpectrum (𝓞 K)) : v.valuation K (f x / f (b : 𝓞 K)) ≤ 1 := by
    rw [Valuation.map_div,div_le_one₀ ((v.valuation K).pos_iff.mpr h0)]
    unfold f
    rw [HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.valuation_of_algebraMap]
    exact hle v
  obtain ⟨y,hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 K) (K := K) (f x / f (b : 𝓞 K)) hq
  change f y = f x / f (b : 𝓞 K) at hy
  refine Ideal.mem_span_singleton.mpr ⟨y,?_⟩
  apply IsFractionRing.injective (𝓞 K) K
  change f x = f ((b : 𝓞 K) * y)
  rw [map_mul,hy,mul_div_cancel₀ _ h0]

def rayLocal (v : HeightOneSpectrum (𝓞 K)) : finiteUnits K →* v.adicCompletionIntegers K where
  toFun u := ⟨u.val.val.2 v,(u.property v).le⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

def rayIntegral (K : Type) [Field K] [NumberField K] (b : ℕ) :
    finiteUnits K →* RayProduct K b where
  toFun u v := Ideal.Quotient.mk (rayIdeal b v.val) (rayLocal v.val u)
  map_one' := by
    funext v
    change Ideal.Quotient.mk (rayIdeal b v.val) (rayLocal v.val 1) = 1
    rw [map_one,map_one]
  map_mul' a c := by
    funext v
    change Ideal.Quotient.mk (rayIdeal b v.val) (rayLocal v.val (a*c)) =
      Ideal.Quotient.mk (rayIdeal b v.val) (rayLocal v.val a) *
      Ideal.Quotient.mk (rayIdeal b v.val) (rayLocal v.val c)
    rw [map_mul,map_mul]

def rayReduction (K : Type) [Field K] [NumberField K] (b : ℕ) :
    finiteUnits K →* (RayProduct K b)ˣ := (rayIntegral K b).toHomUnits

def rayKernel (K : Type) [Field K] [NumberField K] (b : ℕ) : Subgroup (finiteUnits K) :=
  (rayReduction K b).ker

theorem mem_rayKernel (b : ℕ) (u : finiteUnits K) :
    u ∈ rayKernel K b ↔ ∀ v : HeightOneSpectrum (𝓞 K), (b : 𝓞 K) ∈ v.asIdeal →
      Valued.v (u.val.val.2 v - 1) ≤ v.intValuation (b : 𝓞 K) := by
  have h (v : RayPlace K b) : rayIntegral K b u v = 1 ↔
      Valued.v (u.val.val.2 v.val - 1) ≤ v.val.intValuation (b : 𝓞 K) := by
    change Ideal.Quotient.mk (rayIdeal b v.val) (rayLocal v.val u) = 1 ↔ _
    rw [← map_one (Ideal.Quotient.mk (rayIdeal b v.val)),Ideal.Quotient.eq,rayIdeal_mem]; rfl
  constructor
  · intro hu v hv
    have he : rayIntegral K b u = 1 :=
      congrArg Units.val (show rayReduction K b u = 1 from hu)
    exact (h ⟨v,hv⟩).mp (congrFun he ⟨v,hv⟩)
  · intro hu
    change rayReduction K b u = 1
    apply Units.ext
    funext v
    exact (h v).mpr (hu v.val v.property)

theorem rayKernel_open (K : Type) [Field K] [NumberField K] (hb : 0 < b) :
    IsOpen (rayKernel K b : Set (finiteUnits K)) := by
  have he : (rayKernel K b : Set (finiteUnits K)) =
      {u : finiteUnits K | ∀ v : HeightOneSpectrum (𝓞 K), (b : 𝓞 K) ∈ v.asIdeal →
        Valued.v (u.val.val.2 v - 1) ≤ v.intValuation (b : 𝓞 K)} :=
    Set.ext fun u => mem_rayKernel b u
  rw [he]
  exact ray_open hb

def circleResidue {R : Type} [CommRing R] [Fintype Rˣ] (η : MulChar R ℂ) : Rˣ →* Circle where
  toFun x := ⟨η (x : R),mem_sphere_zero_iff_norm.mpr
    (Complex.norm_eq_one_of_mem_rootsOfUnity (η.apply_mem_rootsOfUnity x))⟩
  map_one' := by
    apply Circle.ext
    exact map_one η
  map_mul' x y := by
    apply Circle.ext
    exact map_mul η (x : R) (y : R)

theorem finite_character (hb : 0 < b) (η : MulChar (labelRing K b) ℂ) :
    ∃ χ : finiteUnits K →ₜ* Circle, (∀ u ∈ rayKernel K b, χ u = 1) ∧
    ∀ (u : finiteUnits K) (x : 𝓞 K),
      IsUnit (reduceLabel K b x) →
      (∀ v : HeightOneSpectrum (𝓞 K), (b : 𝓞 K) ∈ v.asIdeal →
        u.val.val.2 v = algebraMap (𝓞 K) (v.adicCompletion K) x) →
      (χ u : ℂ) = η (reduceLabel K b x) := by
  let : Finite (labelRing K b)ˣ := residue_units_finite K hb
  let : Fintype (labelRing K b)ˣ := Fintype.ofFinite _
  let i : (labelRing K b)ˣ →* (RayProduct K b)ˣ := Units.map (rayGlobal K b).toMonoidHom
  have hi : Function.Injective i :=
    Units.map_injective (f := (rayGlobal K b).toMonoidHom) (rayGlobal_injective K hb)
  obtain ⟨ψ,hψ⟩ := extend_unitary (A := (labelRing K b)ˣ) (G := (RayProduct K b)ˣ) i hi (circleResidue η)
  let f := ψ.comp (rayReduction K b)
  have hc : Continuous f := by
    refine continuous_of_tendsto_nhds_one f ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(rayKernel_open K hb).mem_nhds (rayKernel K b).one_mem] with u hu
    change rayReduction K b u = 1 at hu
    change 1 = ψ (rayReduction K b u)
    rw [hu,map_one]
  refine ⟨⟨f,hc⟩,?_,?_⟩
  · intro u hu
    change rayReduction K b u = 1 at hu
    change ψ (rayReduction K b u) = 1
    rw [hu,map_one]
  intro u x hx hu
  have he : rayReduction K b u = i hx.unit := by
    apply Units.ext
    change rayIntegral K b u = rayGlobal K b hx.unit.val
    rw [hx.unit_spec]
    funext v
    have hl : rayLocal v.val u = algebraMap (𝓞 K) (v.val.adicCompletionIntegers K) x :=
      Subtype.ext (hu v.val v.property)
    exact congrArg (Ideal.Quotient.mk (rayIdeal b v.val)) hl
  change (ψ (rayReduction K b u) : ℂ) = _
  rw [he,hψ]
  exact congrArg η hx.unit_spec

end SarnakK.Hecke
