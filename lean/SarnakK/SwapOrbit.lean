module

public import SarnakK.HarmonicDilation
public import SarnakK.SwapAvoidance

/-!
# Prime exchange on finite harmonic windows

On the slice `p ∣ n`, evaluate the original cylinder at `q * (n / p)`.
The new sites are obtained by multiplication by `p / q`. With unscaled
divisibility indicators the change in harmonic mass is `mass q / mass p`.
The exterior target only needs to be equivariant on the two slices.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

def swapIndicator (a n : 𝓞 K) : ℝ := if a ∣ n then 1 else 0

def swapTest (p q : 𝓞 K) (C : 𝓞 K → (K → ℝ) → ℝ)
    (n : 𝓞 K) (X : K → ℝ) : ℝ :=
  C (q * PrimeTransfer.quotient p n) (fun i => X ((p : K) / q * i))

theorem pull_indicator {a : 𝓞 K} (ha : a ≠ 0) (T : Finset (𝓞 K))
    (f : 𝓞 K → (K → ℝ) → ℝ) :
    (∑ n ∈ T, swapIndicator a n * f n (orbit n) / mass n) =
    (∑ m ∈ T.preimage (fun m => a*m) (fun _ _ _ _ h => mul_left_cancel₀ ha h),
      f (a*m) (dilate a (orbit m)) / mass m) / mass a := by
  apply (eq_div_iff (mass_pos ha).ne').mpr
  rw [← pull_harmonic ha T f, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : a ∣ n
  · rw [swapIndicator, divisor, ite_eq_left h, ite_eq_left h]
    ring
  · simp [swapIndicator, divisor, h]

variable {p q : 𝓞 K}

theorem swap_test_orbit (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (C : 𝓞 K → (K → ℝ) → ℝ) (m : 𝓞 K) :
    swapTest p q C (p*m) (dilate p (orbit m)) = C (q*m) (dilate q (orbit m)) := by
  unfold swapTest
  rw [PrimeTransfer.quotient_mul (PrimeTransfer.prime_sign hp).1,
    show (fun i : K => dilate p (orbit m) ((p : K) / q * i)) = dilate q (orbit m) from
      funext (swap_read hq hp (orbit m))]

/-- The forbidden set is disjoint from all sites read by the new test.
The observable is free to use the arithmetic coordinate `n`. -/
theorem swap_test_away (I E : Finset K) (hzero : 0 ∉ I)
    (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (hne : Ideal.span {p} ≠ Ideal.span {q})
    (hbig : swapCutoff I E < Ideal.absNorm (Ideal.span {q}))
    (C : 𝓞 K → (K → ℝ) → ℝ)
    (hloc : ∀ n (X Y : K → ℝ), (∀ i ∈ I, X i = Y i) → C n X = C n Y)
    (n : 𝓞 K) (X Y : K → ℝ) (hag : ∀ i ∉ E, X i = Y i) :
    swapTest p q C n X = swapTest p q C n Y := by
  unfold swapTest
  apply hloc
  intro i hi
  have hi0 : i ≠ 0 := by
    intro he
    exact hzero (he ▸ hi)
  exact hag _ (swap_avoids I E hq hp (Ne.symm hne) hbig hi hi0)

omit [NumberField K] in
/-- A finite residue observation remains finite after dividing out the
first mark. The new period is the product of the mark and the original
period, even if the mark divides that period. -/
theorem swap_test_residue (hp : p ≠ 0) (q : 𝓞 K) (I : Ideal (𝓞 K))
    (C : 𝓞 K → (K → ℝ) → ℝ) (hc : ∀ x y, x - y ∈ I → ∀ X, C x X = C y X)
    (n m : 𝓞 K) (h : n - m ∈ Ideal.span {p} * I) :
    swapIndicator p n = swapIndicator p m ∧
      ∀ X, swapTest p q C n X = swapTest p q C m X := by
  obtain ⟨z,hz,he⟩ := Ideal.mem_span_singleton_mul.mp h
  have hd : p ∣ n - m := ⟨z, he.symm⟩
  have hiff : p ∣ n ↔ p ∣ m := by
    constructor
    · intro hn
      simpa only [sub_sub_cancel] using dvd_sub hn hd
    · intro hm
      simpa only [sub_add_cancel] using dvd_add hd hm
  refine ⟨by simp only [swapIndicator, hiff], ?_⟩
  intro X
  unfold swapTest
  by_cases hn : p ∣ n
  · have hm := hiff.mp hn
    obtain ⟨a,ha⟩ := hn
    obtain ⟨b,hb⟩ := hm
    rw [ha, hb, ← mul_sub] at he
    have hab : a - b ∈ I := (mul_left_cancel₀ hp he) ▸ hz
    rw [ha, hb, PrimeTransfer.quotient_mul hp, PrimeTransfer.quotient_mul hp]
    apply hc
    rw [← mul_sub]
    exact I.mul_mem_left q hab
  · have hm := mt hiff.mpr hn
    simp [PrimeTransfer.quotient, hn, hm]

/-- Take `g = abs` for the first moment or `g x = x ^ 2` for the
squared error. Inclusion is only needed for the hits in the first
window, and no regularity of the two finite windows is used. -/
theorem swap_harmonic_error (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (S T : Finset (𝓞 K)) (hst : ∀ m, p*m ∈ S → q*m ∈ T)
    (C F : 𝓞 K → (K → ℝ) → ℝ) (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hFp : ∀ m, p*m ∈ S → F (p*m) (dilate p (orbit m)) =
      weight .liouville p * F m (orbit m))
    (hFq : ∀ m, q*m ∈ T → F (q*m) (dilate q (orbit m)) =
      weight .liouville q * F m (orbit m)) :
    (∑ n ∈ S, swapIndicator p n * g (swapTest p q C n (orbit n) - F n (orbit n)) / mass n) ≤
      mass q / mass p *
        ∑ n ∈ T, swapIndicator q n * g (C n (orbit n) - F n (orbit n)) / mass n := by
  obtain ⟨hp0, ep⟩ := PrimeTransfer.prime_sign hp
  obtain ⟨hq0, eq⟩ := PrimeTransfer.prime_sign hq
  rw [pull_indicator hp0 S (fun n X => g (swapTest p q C n X - F n X)),
    pull_indicator hq0 T (fun n X => g (C n X - F n X)),
    div_mul_div_comm, mul_comm (mass q), mul_div_mul_right _ _ (mass_pos hq0).ne']
  have hsub :
      S.preimage (fun m => p*m) (fun _ _ _ _ h => mul_left_cancel₀ hp0 h) ⊆
      T.preimage (fun m => q*m) (fun _ _ _ _ h => mul_left_cancel₀ hq0 h) :=
    fun m hm => Finset.mem_preimage.mpr (hst m (Finset.mem_preimage.mp hm))
  refine div_le_div_of_nonneg_right ?_ (mass_pos hp0).le
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · apply le_of_eq
    refine Finset.sum_congr rfl fun m hm => ?_
    have hs := Finset.mem_preimage.mp hm
    rw [swap_test_orbit hp hq, hFp m hs, hFq m (hst m hs), ep, eq]
  · intro m _ _
    exact div_nonneg (hg _) (Nat.cast_nonneg _)

end SarnakK.OrdinaryLaw
