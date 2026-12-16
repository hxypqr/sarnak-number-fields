module

public import SarnakK.PrimeTransfer

/-! # Opening one ordered mark in a finitely supported lattice sum -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {P : Finset (𝓞 K)} {F : 𝓞 K → ℂ}

omit [NumberField K] in
theorem finite_pull {a : 𝓞 K} (ha : a ≠ 0) (hf : Function.HasFiniteSupport F) :
    Function.HasFiniteSupport (fun x => F (a*x)) := by
  have hi : Function.Injective (fun x => a*x) := fun _ _ he => mul_left_cancel₀ ha he
  exact Set.Finite.preimage hi.injOn hf

theorem ordered_peel (hp : ∀ p ∈ P, p ≠ 0) (hf : Function.HasFiniteSupport F) (j : ℕ) :
    HasSum (fun n => orderedMass P (j+1) n * F n)
      ((∑ p ∈ P, ∑' x, orderedMass P j x * F (p*x)) / mass P) := by
  let g := fun p n => if p ∣ n then orderedMass P j (quotient p n) * F n else 0
  have h (p) (hP : p ∈ P) : HasSum (g p) (∑' x, orderedMass P j x * F (p*x)) := by
    have hi : Function.Injective (fun x => p*x) := fun _ _ he => mul_left_cancel₀ (hp _ hP) he
    refine (hi.hasSum_iff (f := g p) ?_).mp ?_
    · intro n hn
      exact ite_eq_right (show ¬ p ∣ n by
        rintro ⟨x,hx⟩
        exact hn ⟨x,hx.symm⟩)
    have hs : Summable (fun x => orderedMass P j x * F (p*x)) := by
      apply summable_of_hasFiniteSupport
      exact (finite_pull (hp p hP) hf).subset (fun x hx => right_ne_zero_of_mul hx)
    refine hs.hasSum.congr_fun ?_
    intro x
    rw [Function.comp_apply]
    simp only [g,ite_eq_left (dvd_mul_right _ _),quotient_mul (hp _ hP)]
  refine ((hasSum_sum (s := P) (f := g)
    (a := fun p => ∑' x, orderedMass P j x * F (p*x)) h).div_const (mass P)).congr_fun ?_
  intro n
  rw [orderedMass,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro p _
  unfold g
  split <;> ring

end SarnakK.PrimeTransfer
