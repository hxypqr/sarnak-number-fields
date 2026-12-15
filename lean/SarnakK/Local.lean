module

public import SarnakK.Diagonal
public import SarnakK.Disjointness

/-!
# Local uniformity of the principal-ideal Liouville weight

The cube average uses every additive cube contained in the given box,
including degenerate cubes. The ambient average uses all archimedean
places and the normalizer `X ^ [K : ℚ]`. The diagonal argument is applied
separately at each fixed order and each fixed annulus.
-/

@[expose] public section

namespace SarnakK
open Filter Topology NumberField
open scoped Classical NumberField

section Cubes
variable {G : Type} [AddCommGroup G]

/-- An origin and its `s` neighbours determine the increments uniquely.
Index a vertex by the directions in which its bit equals one. -/
def cubeVertex (B : Finset G) (s : ℕ) (p : B × (Fin s → B)) (ω : Finset (Fin s)) : G :=
  (p.1 : G) + ∑ j ∈ ω, ((p.2 j : G) - (p.1 : G))

@[simp] theorem cubeVertex_empty (B : Finset G) (s : ℕ) (p : B × (Fin s → B)) :
    cubeVertex B s p ∅ = (p.1 : G) := by
  simp [cubeVertex]

@[simp] theorem cubeVertex_singleton (B : Finset G) (s : ℕ) (p : B × (Fin s → B))
    (j : Fin s) : cubeVertex B s p {j} = (p.2 j : G) := by
  simp [cubeVertex]

/-- The all-vertices filter also checks the non-adjacent vertices.
There is no injectivity test on the resulting vertex map. -/
noncomputable def cubesIn (B : Finset G) (s : ℕ) : Finset (B × (Fin s → B)) :=
  Finset.univ.filter (fun p => ∀ ω : Finset (Fin s), cubeVertex B s p ω ∈ B)

theorem cubesIn_nonempty {B : Finset G} (hB : B.Nonempty) (s : ℕ) :
    (cubesIn B s).Nonempty := by
  obtain ⟨x, hx⟩ := hB
  refine ⟨(⟨x, hx⟩, fun _ => ⟨x, hx⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro ω
  simp [cubeVertex, hx]

/-- The normalized Gowers quantity for a real function. Conjugation on
the odd vertices acts trivially. The empty box has average zero. -/
noncomputable def boxUniformity (B : Finset G) (s : ℕ) (f : G → ℝ) : ℝ :=
  ((∑ p ∈ cubesIn B s, ∏ ω : Finset (Fin s), f (cubeVertex B s p ω)) /
    ((cubesIn B s).card : ℝ)) ^ (((2 : ℝ) ^ s)⁻¹)

theorem boxUniformity_one {B : Finset G} (hB : B.Nonempty) (s : ℕ) :
    boxUniformity B s (fun _ => 1) = 1 := by
  have hp : (0 : ℝ) < (cubesIn B s).card := by
    exact_mod_cast Finset.card_pos.mpr (cubesIn_nonempty hB s)
  simp [boxUniformity, hp.ne']

end Cubes

variable {K : Type} [Field K] [NumberField K]

/-- Simultaneous constraints at all embeddings. Conjugate embeddings
give identical tests and do not duplicate the summands. -/
def inAnnulus (L X : ℝ) (n : 𝓞 K) : Prop :=
  ∀ φ : K →+* ℂ, X / L ≤ ‖φ (n : K)‖ ∧ ‖φ (n : K)‖ ≤ L * X

theorem annulus_finite (K : Type) [Field K] [NumberField K] (L X : ℝ) :
    {n : 𝓞 K | inAnnulus L X n}.Finite := by
  refine Set.Finite.of_injOn (f := algebraMap (𝓞 K) K) ?_
    RingOfIntegers.coe_injective.injOn (Embeddings.finite_of_norm_le K ℂ (L * X))
  intro n hn
  exact ⟨SetLike.coe_mem n, fun φ => (hn φ).2⟩

noncomputable def annulus (K : Type) [Field K] [NumberField K] (L X : ℝ) :
    Finset (𝓞 K) :=
  (annulus_finite K L X).toFinset

@[simp] theorem mem_annulus {L X : ℝ} {n : 𝓞 K} :
    n ∈ annulus K L X ↔ inAnnulus L X n := by
  simp [annulus]

/-- The quantity `U_{s,L}(h,X)` of the local criterion, in integral coordinates. -/
noncomputable def localAverage (e : 𝓞 K ≃+ (Fin (Module.finrank ℚ K) → ℤ))
    (s : ℕ) (L : ℝ) (h : ℕ) (X : ℝ) : ℝ :=
  (∑ n ∈ annulus K L X, boxUniformity (cube e h) s
    (fun i => weight .liouville (n + i))) / X ^ Module.finrank ℚ K

/-- The Gowers conclusion of the short-box estimate, restricted to the
annuli needed for the local criterion. This remains an analytic input. -/
def ShortBoxInput (e : 𝓞 K ≃+ (Fin (Module.finrank ℚ K) → ℤ)) : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ L : ℝ, 1 < L → ShortBoxDecay (localAverage e s L)

/-- The ambient threshold is allowed to depend on the fixed side length. -/
def LocalUniformity (e : 𝓞 K ≃+ (Fin (Module.finrank ℚ K) → ℤ)) : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ L : ℝ, 1 < L → RegularLocal (localAverage e s L)

theorem localUniformity_of_shortBoxInput {e : 𝓞 K ≃+ (Fin (Module.finrank ℚ K) → ℤ)}
    (h : ShortBoxInput e) : LocalUniformity e :=
  fun s hs L hL => regularLocal_of_shortBoxDecay (h s hs L hL)

theorem LocalUniformity.iterated_limit {e : 𝓞 K ≃+ (Fin (Module.finrank ℚ K) → ℤ)}
    (hu : LocalUniformity e) (s : ℕ) (hs : 2 ≤ s) (L : ℝ) (hL : 1 < L) :
    Tendsto (fun h => limsup (localAverage e s L h) atTop) atTop (𝓝 0) :=
  tendsto_limsup_of_regularLocal (hu s hs L hL)

end SarnakK
