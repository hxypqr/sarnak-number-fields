module

public import SarnakK.PairClass

/-!
# Prime weights for the final replacement

The fixed-cutoff model attains its maximum modulus at the unit 1.
On translated cubes the two-form input already supplies every mixed
moment, including the unweighted and single-vertex cases.
-/

@[expose] public section
namespace SarnakK
open Filter Topology LocalFactor PrimeClasses
open scoped NumberField Classical BigOperators

theorem principalMangoldt_nonneg {K : Type} [Field K] [NumberField K] (x : 𝓞 K) :
    0 ≤ principalMangoldt x :=
  PrimeClasses.mangoldt_nonneg K x

theorem primeModel_bounded (K : Type) [Field K] [NumberField K] (w : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : 𝓞 K, |primeModel K w x| ≤ C := by
  refine ⟨|primeModel K w 1| + 1, by positivity, fun x => ?_⟩
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  simp only [primeModel, abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
  by_cases hp : p.Prime
  · by_cases hx : IsUnit (reduceMod K p x) <;> simp [primeModelFactor, hp, bad, hx]
  · simp [primeModelFactor, hp]

theorem prime_regular_of_twoForms {K : Type} [Field K] [NumberField K] {m : ℕ}
    (e : Coordinates K) {h : ℝ → ℕ} (hh : Tendsto h atTop atTop) (a : ℝ → 𝓞 K)
    (_hm : 2 ≤ m)
    (hprime : KaiTwoFormInput K (translateWindow (fun R => cube e (h R + 1)) a) m) :
    PrimeMixedInput K (translateWindow (fun R => cube e (h R + 1)) a) m := by
  obtain ⟨C,hC,hc⟩ := cubeCount_lower e m
  have ht : Tendsto (fun R => h R + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hh
  exact mixed_of_classes K _ _ (classes_of_nonempty
    (translate_regular (growing_cube_regular e hh) a)
    (translate_lower ⟨C,hC,ht.eventually hc⟩ a) (nonempty_of_twoForms K _ _ hprime))

end SarnakK
