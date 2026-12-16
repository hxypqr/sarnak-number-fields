module

public import SarnakK.SignBridgeHarmonic
public import SarnakK.SignBridgeWeights

/-!
# Actual prime dilation maps on finite harmonic windows

The two maps are adjoint with no boundary hypothesis. If the support
of the tested function has its images and preimages in the carrier,
the mixed Gram identity and the marked energy formula are exact.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable (Ω P : Finset (𝓞 K))

def pullLinear (p : 𝓞 K) : Test →ₗ[ℝ] Test where
  toFun := primePull p
  map_add' x y := by funext n; simp [primePull,add_comm]
  map_smul' _ _ := by funext n; simp [primePull]

def band (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p})) :
    DilationBand ↥P (Space Ω) where
  w := bandWeights P
  nonneg := bandWeights_nonneg _
  mass := bandWeights_sum hne hp
  pull p := (project Ω).comp ((pullLinear p.val).comp (extend Ω))
  push p x := project Ω (primePush p.val (extend Ω x))
  dual p x y := by
    change inner ℝ x (project Ω (primePull p.val (extend Ω y))) = _
    rw [real_inner_comm,project_pair,testCross_comm,project_pair,
      prime_adjoint (prime_sign (hp p.val p.property)).1]

variable {Ω P} {A : 𝓞 K → ℂ}

theorem band_lower (Ω : Finset (𝓞 K)) (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (x : Space Ω) :
    (band Ω P hne hp).lower x = project Ω (lower P (extend Ω x)) := by
  rw [lower_eq_weighted,map_sum,← Finset.sum_coe_sort]
  simp only [DilationBand.lower,DilationBand.mean,map_smul]
  rfl

theorem band_upper (Ω : Finset (𝓞 K)) (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (x : Space Ω) :
    (band Ω P hne hp).upper x = project Ω (averagePush P (extend Ω x)) := by
  rw [averagePush,map_sum,← Finset.sum_coe_sort]
  simp only [DilationBand.upper,DilationBand.mean,map_smul]
  rfl

structure Fits (Ω P : Finset (𝓞 K)) (A : Test) : Prop extends InWindow Ω A where
  forward : ∀ p ∈ P, ∀ n, A n ≠ 0 → p*n ∈ Ω
  back : ∀ p ∈ P, ∀ n, A (p*n) ≠ 0 → n ∈ Ω

omit [NumberField K] in
theorem Fits.pull (h : Fits Ω P A) {p : 𝓞 K} (hp : p ∈ P) :
    InWindow Ω (primePull p A) := by
  refine ⟨fun n => by simp [primePull,h.real],by simp [primePull,h.zero],?_⟩
  intro n hn
  have hz : A (p*n) = 0 := by_contra fun hne => hn (h.back p hp n hne)
  simp [primePull,hz]

theorem Fits.push (h : Fits Ω P A) {p : 𝓞 K} (hp : p ∈ P) (hn : p ≠ 0) :
    InWindow Ω (primePush p A) := by
  constructor
  · intro n
    unfold primePush
    split <;> simp [h.real]
  · simpa [h.zero] using primePush_mul hn A 0
  intro n hout
  by_cases hd : p ∣ n
  · obtain ⟨m,rfl⟩ := hd
    have hz : A m = 0 := by_contra fun hne => hout (h.forward p hp m hne)
    rw [primePush_mul hn,hz,smul_zero,neg_zero]
  simp [primePush,hd]

theorem InWindow.pull_apply (h : InWindow Ω A) (hne : P.Nonempty)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (i : ↥P) :
    (band Ω P hne hp).pull i (project Ω A) = project Ω (primePull i.val A) := by
  change project Ω (primePull i.val (extend Ω (project Ω A))) = _
  rw [h.recover]

theorem InWindow.push_apply (h : InWindow Ω A) (hne : P.Nonempty)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (i : ↥P) :
    (band Ω P hne hp).push i (project Ω A) = project Ω (primePush i.val A) := by
  change project Ω (primePush i.val (extend Ω (project Ω A))) = _
  rw [h.recover]

theorem Fits.distinct (h : Fits Ω P A) (hne : P.Nonempty)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (i j : ↥P) (hne' : i ≠ j) :
    let U := band Ω P hne hp
    let a := project Ω A
    inner ℝ (U.push i a) (U.push j a) = inner ℝ (U.pull j a) (U.pull i a) := by
  dsimp only
  rw [h.push_apply,h.push_apply,h.pull_apply,h.pull_apply,
    (h.push j.property (prime_sign (hp _ j.property)).1).pair,(h.pull i.property).pair]
  exact primePush_off_diagonal (hp _ i.property) (hp _ j.property)
    (fun he => hne' (Subtype.ext (hi i.property j.property he.symm))) A

theorem Fits.energy (h : Fits Ω P A) (hne : P.Nonempty)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) :
    (band Ω P hne hp).energy (project Ω A) = testCross A (orderedMass P 1 * A) := by
  rw [DilationBand.energy,← push_pull_mark hp,cross_weighted P A h.finite,
    ← Finset.sum_coe_sort P]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.pull_apply,(h.pull i.property).norm,testCross_comm,
    prime_adjoint (prime_sign (hp _ i.property)).1,testCross_self]
  rfl

end SarnakK.WeightedDescent.Harmonic
