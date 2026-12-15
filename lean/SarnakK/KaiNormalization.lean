module

public import SarnakK.PairClass

/-!
# Normalizing the affine lattice averages in the linear forms input

For fixed sieve cutoff, take the mean on the actual lattice domain
after substituting a residue class. The density of that domain among all
cubes is computed separately by equidistribution. For a single vertex
the two independent copies pay the square of the density.

The arithmetic input here is a specialization in terms of lattice
averages. To use a theorem stated with Euclidean volumes one must check
the domain, scale and volume comparison for the chosen windows.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses
open KaiForms Filter Topology
open scoped Classical BigOperators NumberField

variable {m : ℕ}

section Definitions
variable (K : Type) [Field K] [NumberField K]

def latticeAverage (B : Finset (𝓞 K)) (w : ℕ) (S : Finset (Finset (Fin m)))
    (b : CubeSpace (𝓞 K) m) : ℝ :=
  𝔼 z ∈ latticeDomain K B w b, ∏ v ∈ S,
    principalMangoldt (vertex (𝓞 K) v (b + (classModulus w : 𝓞 K) • z))

def pairAverage (B : Finset (𝓞 K)) (w : ℕ) (v : Finset (Fin m))
    (b : CubeSpace (𝓞 K) m) : ℝ :=
  let D := latticeDomain K B w b
  let f (z : CubeSpace (𝓞 K) m) :=
    principalMangoldt (vertex (𝓞 K) v (b + (classModulus w : 𝓞 K) • z))
  𝔼 z ∈ D ×ˢ D, f z.1 * f z.2

private theorem normalize_sum {α : Type} (D : Finset α) (f : α → ℝ) (c : ℝ) :
    (∑ x ∈ D, f x) / c = (𝔼 x ∈ D, f x) * ((D.card : ℝ) / c) := by
  rw [← mul_div_assoc, mul_comm _ (D.card : ℝ), Finset.card_mul_expect]

theorem latticeMoment_eq_average (B : Finset (𝓞 K)) (w : ℕ)
    (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m) :
    latticeMoment K B w S b = latticeAverage K B w S b *
      ((latticeDomain K B w b).card / ((cubesIn B m).card : ℝ)) := by
  unfold latticeMoment latticeAverage
  rw [normalize_sum]

theorem pairMoment_eq_average (B : Finset (𝓞 K)) (w : ℕ)
    (v : Finset (Fin m)) (b : CubeSpace (𝓞 K) m) :
    pairMoment K B w v b = pairAverage K B w v b *
      ((latticeDomain K B w b).card / ((cubesIn B m).card : ℝ)) ^ 2 := by
  dsimp only [pairMoment, pairAverage]
  rw [normalize_sum, Finset.card_product, Nat.cast_mul, div_pow, sq ((latticeDomain K B w b).card : ℝ)]

/-- Both input statements use at least two forms. The sieve level and
the residue representative are fixed before taking the large-box limit. -/
def KaiAverageInput (B : ℝ → Finset (𝓞 K)) (m : ℕ) : Prop :=
  ∀ w : ℕ, 2 ≤ w →
    (∀ S : Finset (Finset (Fin m)), 2 ≤ S.card → ∀ b : CubeSpace (𝓞 K) m,
      Tendsto (fun P => latticeAverage K (B P) w S b) atTop
        (𝓝 ((NumberField.dedekindZeta_residue K)⁻¹ ^ S.card *
          (∏' p, latticeFactor K w S b p)))) ∧
    (∀ (v : Finset (Fin m)) (b : CubeSpace (𝓞 K) m),
      Tendsto (fun P => pairAverage K (B P) w v b) atTop
        (𝓝 ((NumberField.dedekindZeta_residue K)⁻¹ ^ 2 *
          (∏' p, pairFactor K w v b p))))

end Definitions

variable {K : Type} [Field K] [NumberField K]

theorem latticeDomain_density {B : ℝ → Finset (𝓞 K)}
    (reg : RegularWindows B (fun R => ((B R).card : ℝ))) (lower : CubeLower B m)
    (w : ℕ) (b : CubeSpace (𝓞 K) m) :
    Tendsto (fun R => (latticeDomain K (B R) w b).card / ((cubesIn (B R) m).card : ℝ))
      atTop (𝓝 (1 / (classModulus w : ℝ) ^ (Module.finrank ℚ K * (m+1)))) := by
  have h := empty_class reg lower (cubeResidues K w b)
  simp only [primeClassMoment_eq_lattice, card_residues, Nat.cast_pow, latticeMoment,
    Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

theorem normalize_kai_averages {B : ℝ → Finset (𝓞 K)}
    (reg : RegularWindows B (fun R => ((B R).card : ℝ))) (lower : CubeLower B m)
    (hprime : KaiAverageInput K B m) : KaiTwoFormInput K B m := by
  intro w hw
  obtain ⟨hmany,hpair⟩ := hprime w hw
  constructor
  · intro S hS b
    have h := (hmany S hS b).mul (latticeDomain_density reg lower w b)
    simpa only [latticeMoment_eq_average, mul_one_div] using h
  · intro v b
    have h := (hpair v b).mul ((latticeDomain_density reg lower w b).pow 2)
    simpa only [pairMoment_eq_average, div_pow, one_pow, mul_one_div] using h

/-- The normalization is valid for arbitrary translates. Obtaining the
input from a linear forms estimate can restrict the size of the translate. -/
theorem kaiTwoFormInput_of_average (e : Coordinates K) {h : ℝ → ℕ}
    (hh : Tendsto h atTop atTop) (a : ℝ → 𝓞 K) (m : ℕ)
    (hprime : KaiAverageInput K (translateWindow (fun R => cube e (h R + 1)) a) m) :
    KaiTwoFormInput K (translateWindow (fun R => cube e (h R + 1)) a) m := by
  obtain ⟨C,hC,hc⟩ := cubeCount_lower e m
  have ht : Tendsto (fun R => h R + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hh
  exact normalize_kai_averages (translate_regular (growing_cube_regular e hh) a)
    (translate_lower ⟨C,hC,ht.eventually hc⟩ a) hprime

end SarnakK.PrimeClasses
