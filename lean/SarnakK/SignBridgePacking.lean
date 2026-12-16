module

public import SarnakK.SignBridgeRange
public import SarnakK.SignBridgeAuxTop

/-!
# Simultaneous packing bounds for the two levels

The alignment side can be any dyadic integer at least the top scale.
Both packing constants are fixed before choosing the side, top scale,
candidate range and the test dictionary.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Filter Topology PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem top_caps (e : Coordinates K) (T : ℕ → Finset (𝓞 K))
    (hi : ∀ n, Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑(T n))
    (hp : ∀ n, ∀ p ∈ T n, Prime (Ideal.span {p}) ∧
      (Ideal.absNorm (Ideal.span {p}) : ℝ) ∈ Set.Icc
        (3/4 * (n : ℝ)^dK) (5/4 * (n : ℝ)^dK)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, P ≤ 2^m →
      TopCap e (2^m) (T P) (5/4) c := by
  obtain ⟨c,hc,h⟩ := ideal_rows e
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h)
  have hx : Tendsto (fun n : ℕ => (n:ℝ)^dK) atTop atTop :=
    (tendsto_pow_atTop (by exact (Module.finrank_pos (R := ℚ) (M := K)).ne')).comp
      tendsto_natCast_atTop_atTop
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop N,hx.eventually (eventually_gt_atTop ((2:ℝ)^dK / (3/4)))]
    with P hn hb m hm
  have hprime (x : 𝓞 K) (hx : x ∈ T P) := (hp P x hx).1
  refine ⟨?_,principal_primes_coprime _ hprime (hi P),fun p h => (hprime _ h).ne_zero,
    by positivity,hc,?_,?_⟩
  · intro x hx
    apply dyadic_prime_coprime m (Ideal.isPrime_of_prime (hprime _ hx))
    have hlo : (2:ℝ)^dK < 3/4 * (P:ℝ)^dK := by
      rw [mul_comm]
      exact (div_lt_iff₀ (by positivity)).mp hb
    exact_mod_cast hlo.trans_le (hp _ _ hx).2.1
  · intro x hx
    exact (hp _ _ hx).2.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) _) (by positivity))
  intro x hx
  exact hN _ (hn.trans hm) (fun y : ↥(cube e (2^m)) => -y.val)
    (neg_cube_injective e _) (neg_cube_diameter e) _ (hprime _ hx).ne_zero

theorem auxiliary_packing (e : Coordinates K) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℕ in atTop, ∀ {α : Type} {T : Finset (𝓞 K)}
      {H : ℕ}, P ≤ H → ∀ U : AuxiliaryBands α H T,
      (∀ x, (Ideal.absNorm (U.ideal x) : ℝ) ≤ auxiliaryCeiling dK r P) → U.packed e C := by
  obtain ⟨C,hC,h⟩ := cube_block_counts e
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop N,
    auxiliaryCeiling_subpower dK r 2] with P hp hn hg
  intro α T H hH U hu
  let _ := U.single
  have hpow : (P:ℝ) ≤ (H:ℝ)^dK := by
    refine (Nat.cast_le.mpr hH).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ (Nat.one_le_cast.mpr (hp.trans_le hH))
      (show 1 ≤ dK from Module.finrank_pos)
  have hg' := hg.trans hpow
  refine hN H (hn.trans hH) U.ideal (fun x => (U.prime_ideal x).ne_zero) U.coprime ?_ ?_
  · intro x
    refine (hu x).trans (le_trans ?_ hg')
    nlinarith only [auxiliaryCeiling_one dK r P,sq_nonneg (auxiliaryCeiling dK r P)]
  intro x y _
  refine le_trans ?_ hg'
  rw [sq]
  have hle (z : U.Label) := (hu z).trans (le_add_of_nonneg_right zero_le_one)
  exact mul_le_mul (hle x) (hle y) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hle x))

end SarnakK.OrdinaryLaw
