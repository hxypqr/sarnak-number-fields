module

public import SarnakK.FractionalSign

/-!
# Exact marked dilation on every finite harmonic window

No limiting law is needed for this change of variables. A window may
have any shape. Multiplication by a prime need not preserve the axes of
the chosen integral coordinates. The preimage is taken in the ring.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open scoped NumberField Classical
variable {K : Type} [Field K] [NumberField K]

def mass (n : 𝓞 K) : ℝ := Ideal.absNorm (Ideal.span {n})

theorem mass_mul (a b : 𝓞 K) : mass (a*b) = mass a * mass b := by
  unfold mass
  rw [← Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul]

theorem mass_pos {a : 𝓞 K} (ha : a ≠ 0) : 0 < mass a := by
  have h : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact ha
  unfold mass
  exact_mod_cast Nat.pos_of_ne_zero h

def divisor (a n : 𝓞 K) : ℝ := if a ∣ n then mass a else 0

theorem pull_harmonic {a : 𝓞 K} (ha : a ≠ 0) (T : Finset (𝓞 K))
    (f : 𝓞 K → (K → ℝ) → ℝ) :
    (∑ n ∈ T, divisor a n * f n (orbit n) / mass n) =
    ∑ m ∈ T.preimage (fun m => a*m) (fun _ _ _ _ h => mul_left_cancel₀ ha h),
      f (a*m) (dilate a (orbit m)) / mass m := by
  have hpos := mass_pos ha
  let U := T.filter (fun n => a ∣ n)
  rw [← Finset.sum_subset (show U ⊆ T from Finset.filter_subset _ _)
    (show ∀ n ∈ T, n ∉ U → divisor a n * f n (orbit n) / mass n = 0 by
      intro n hn h
      have hh : ¬a ∣ n := fun hdiv => h (Finset.mem_filter.mpr ⟨hn,hdiv⟩)
      simp [divisor, hh])]
  symm
  refine Finset.sum_bij (fun m _ => a*m) ?_ ?_ ?_ ?_
  · intro m hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hm, dvd_mul_right _ _⟩
  · intro x _ y _ h
    exact mul_left_cancel₀ ha h
  · intro n hn
    obtain ⟨hn',m,rfl⟩ := Finset.mem_filter.mp hn
    exact ⟨m,Finset.mem_preimage.mpr hn',rfl⟩
  · intro m _
    rw [divisor, ite_eq_left (dvd_mul_right a m), mass_mul, orbit_dilate ha,
      mul_div_mul_left _ _ hpos.ne']

/-- Finite-window form of removing a top prime in a prediction error.
The only dynamical input is equivariance of the target at this prime. -/
theorem prime_prediction {a : 𝓞 K} (hp : Prime (Ideal.span {a}))
    (S T : Finset (𝓞 K)) (hst : ∀ n ∈ S, a*n ∈ T)
    (W : 𝓞 K → ℝ) (C F : 𝓞 K → (K → ℝ) → ℝ)
    (hw : ∀ n, 0 ≤ W n) (hinv : ∀ n ∈ S, W (a*n) = W n)
    (heq : ∀ n ∈ S, F (a*n) (dilate a (orbit n)) =
      weight .liouville a * F n (orbit n)) :
    (∑ n ∈ S, W n * (C (a*n) (dilate a (orbit n)) + F n (orbit n))^2 / mass n) ≤
      ∑ m ∈ T, divisor a m * (W m * (C m (orbit m) - F m (orbit m))^2) / mass m := by
  obtain ⟨ha,hsgn⟩ := PrimeTransfer.prime_sign hp
  rw [pull_harmonic ha T (fun m X => W m * (C m X - F m X)^2)]
  have hsub : S ⊆ T.preimage (fun m => a*m) (fun _ _ _ _ h => mul_left_cancel₀ ha h) :=
    fun n hn => Finset.mem_preimage.mpr (hst n hn)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · apply le_of_eq
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hinv n hn, heq n hn, hsgn, neg_one_mul, sub_neg_eq_add]
  · intro n _ _
    exact div_nonneg (mul_nonneg (hw _) (sq_nonneg _)) (Nat.cast_nonneg _)

end SarnakK.OrdinaryLaw
