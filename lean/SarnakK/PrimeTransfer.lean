module

public import SarnakK.Arithmetic

/-!
# Prime transfer on the ring of integers

The finite-support form of the identity labelled trlevels in the manuscript.
The second slot is written in conjugated coordinates, so that the pairing is
bilinear. The coefficients of the lowering operator are real.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer

open UniqueFactorizationMonoid
open scoped NumberField Classical
variable {K : Type} [Field K] [NumberField K]

def normN (x : 𝓞 K) : ℂ := Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K)))

lemma normN_mul (x y : 𝓞 K) : normN (x * y) = normN x * normN y := by
  unfold normN
  rw [← Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul]

theorem prime_sign {p : 𝓞 K} (hp : Prime (Ideal.span ({p} : Set (𝓞 K)))) :
    p ≠ 0 ∧ weight .liouville p = -1 := by
  have hn : p ≠ 0 := by
    intro h
    apply hp.ne_zero
    rw [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact h
  exact ⟨hn, by simp [weight, principalFactors, hn, normalizedFactors_irreducible hp.irreducible]⟩

def quotient (p n : 𝓞 K) : 𝓞 K := if h : p ∣ n then Classical.choose h else 0

omit [NumberField K] in
theorem quotient_mul {p : 𝓞 K} (hp : p ≠ 0) (m : 𝓞 K) : quotient p (p*m) = m := by
  have hd : p ∣ p*m := dvd_mul_right _ _
  unfold quotient
  rw [dite_eq_left hd]
  exact mul_left_cancel₀ hp (Classical.choose_spec hd).symm

variable (P : Finset (𝓞 K))

def mass : ℂ := ∑ p ∈ P, 1 / normN p

/-- Normalized divisor mass for ordered lists of length j, with repetitions.
The recursion removes one prime and divides by the reciprocal prime mass. -/
def orderedMass : ℕ → 𝓞 K → ℂ
  | 0, _ => 1
  | j + 1, n =>
      ∑ p ∈ P, if p ∣ n then orderedMass j (quotient p n) / mass P else 0

def level (W : 𝓞 K → ℂ) (j : ℕ) (n : 𝓞 K) : ℂ :=
  (weight .liouville n : ℂ) * W n * orderedMass P j n

def lower (A : 𝓞 K → ℂ) (m : 𝓞 K) : ℂ :=
  ∑ p ∈ P, -A (p * m) / (mass P * normN p)

/-- A finite set containing the support of the lowered test. -/
def preimages (S : Finset (𝓞 K)) : Finset (𝓞 K) :=
  P.biUnion fun p => S.image (quotient p)

def harmonic (S : Finset (𝓞 K)) (F A : 𝓞 K → ℂ) : ℂ :=
  ∑ n ∈ S, F n * A n / normN n

omit [NumberField K] in
private lemma preimage_mem {p m : 𝓞 K} {S : Finset (𝓞 K)} (hp : p ≠ 0)
    (hP : p ∈ P) (hm : p*m ∈ S) : m ∈ preimages P S :=
  Finset.mem_biUnion.mpr ⟨p, hP, Finset.mem_image.mpr ⟨p*m, hm, quotient_mul hp m⟩⟩

theorem lower_support (hP : ∀ p ∈ P, Prime (Ideal.span ({p} : Set (𝓞 K))))
    (S : Finset (𝓞 K)) (A : 𝓞 K → ℂ) (hA : ∀ n ∉ S, A n = 0) :
    ∀ m ∉ preimages P S, lower P A m = 0 := by
  intro m hm
  refine Finset.sum_eq_zero fun p hp => ?_
  have hn : p*m ∉ S := fun h => hm (preimage_mem P (prime_sign (hP p hp)).1 hp h)
  rw [hA _ hn, neg_zero, zero_div]

omit [NumberField K] in
private lemma reindex {p : 𝓞 K} (hp : p ≠ 0) (hP : p ∈ P)
    (S : Finset (𝓞 K)) (f : 𝓞 K → ℂ) (hs : ∀ n ∉ S, f n = 0)
    (hd : ∀ n, ¬p ∣ n → f n = 0) :
    ∑ n ∈ S, f n = ∑ m ∈ preimages P S, f (p*m) := by
  calc
    _ = ∑ n ∈ S.filter (fun n => p ∣ n), f n := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro n hn h
      exact hd n (fun hpn => h (Finset.mem_filter.mpr ⟨hn, hpn⟩))
    _ = ∑ n ∈ (preimages P S).image (fun m => p*m), f n := by
      refine Finset.sum_subset ?_ ?_
      · intro n hn
        obtain ⟨hnS, m, rfl⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_image.mpr ⟨m, preimage_mem P hp hP hnS, rfl⟩
      · intro n hn h
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hn
        exact hs _ (fun hm => h (Finset.mem_filter.mpr ⟨hm, dvd_mul_right _ _⟩))
    _ = _ := Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hp h)

/-- Lowering one prime from an ordered list preserves the harmonic pairing.
All substitutions are in the integer ring itself. -/
theorem trlevels (hP : ∀ p ∈ P, Prime (Ideal.span ({p} : Set (𝓞 K))))
    (W : 𝓞 K → ℂ) (hW : ∀ p ∈ P, ∀ m, W (p*m) = W m)
    (S : Finset (𝓞 K)) (A : 𝓞 K → ℂ) (hA : ∀ n ∉ S, A n = 0) (j : ℕ) :
    harmonic S (level P W (j+1)) A =
      harmonic (preimages P S) (level P W j) (lower P A) := by
  let f (p n : 𝓞 K) : ℂ :=
    (weight .liouville n : ℂ) * W n *
      (if p ∣ n then orderedMass P j (quotient p n) / mass P else 0) * A n / normN n
  have lhs : harmonic S (level P W (j+1)) A = ∑ p ∈ P, ∑ n ∈ S, f p n := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [f, level, orderedMass, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [lhs]
  unfold harmonic lower
  simp only [Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm (s := preimages P S)]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hne, hsign⟩ := prime_sign (hP p hp)
  have hs (n : 𝓞 K) (hn : n ∉ S) : f p n = 0 := by simp [f, hA _ hn]
  have hd (n : 𝓞 K) (hn : ¬p ∣ n) : f p n = 0 := by simp [f, hn]
  rw [reindex P hne hp S (f p) hs hd]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [f, level, ite_eq_left (dvd_mul_right p m), quotient_mul hne, normN_mul,
    liouville_mul, hsign, hW p hp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one,
    div_eq_mul_inv, mul_inv_rev]
  ring

end SarnakK.PrimeTransfer
