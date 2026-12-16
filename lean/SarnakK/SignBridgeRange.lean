module

public import SarnakK.SignBridgeAuxiliary
public import SarnakK.SignBridgeGrowth
public import SarnakK.DyadicDisjoint
public import SarnakK.Transversal

/-!
# Instantiating all candidate bands from a single prime supply

The top scale need not be dyadic. Every auxiliary band in the range
is disjoint from the top primes and coprime to every dyadic side,
with cardinality at least the cube of the lower index.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField PrimeTransfer Filter Topology
open scoped Classical NumberField

def auxiliaryCeiling (d r P : ℕ) : ℝ := 2^(d*r*bandIndex P+1)

theorem auxiliaryCeiling_one (d r P : ℕ) : 1 ≤ auxiliaryCeiling d r P :=
  one_le_pow₀ (by norm_num)

theorem auxiliaryCeiling_subpower (d r n : ℕ) :
    ∀ᶠ P : ℕ in atTop, (auxiliaryCeiling d r P + 1)^n ≤ P := by
  filter_upwards [bandIndex_subpower (d*r) 2 n] with P h
  refine (pow_le_pow_left₀ (by unfold auxiliaryCeiling; positivity) ?_ n).trans h
  rw [show d*r*bandIndex P + 2 = d*r*bandIndex P + 1 + 1 by omega,pow_succ]
  change auxiliaryCeiling d r P + 1 ≤ auxiliaryCeiling d r P * 2
  linarith only [auxiliaryCeiling_one d r P]

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem many_auxiliary {T : ℕ → Finset (𝓞 K)} (h : MitsuiLower T id atTop) :
    ∀ᶠ n : ℕ in atTop, n^3 ≤ (T (2^n)).card := by
  obtain ⟨c,hc,ht⟩ := h
  have hx := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)
  filter_upwards [hx.eventually ht,dyadic_polynomial_count hc] with n hn h
  simp only [id,Nat.cast_pow,Nat.cast_ofNat] at hn
  have hpow : (2:ℝ)^n ≤ ((2:ℝ)^n)^dK := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n))
      (show 1 ≤ dK from Module.finrank_pos)
  have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc.le)
    (Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)))
  exact_mod_cast h.trans (hb.trans hn)

theorem large_dyadic_norm :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^dK < 3/4 * ((2^n : ℕ) : ℝ)^dK := by
  have hx : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hx.eventually (eventually_gt_atTop (2^dK / (3/4)))] with n h
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  have hpow : (2:ℝ)^n ≤ ((2:ℝ)^n)^dK := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n))
      (show 1 ≤ dK from Module.finrank_pos)
  rw [mul_comm]
  exact (div_lt_iff₀ (by positivity)).mp (h.trans_le hpow)

set_option maxHeartbeats 1500000 in
theorem auxiliary_range (T : ℕ → Finset (𝓞 K)) (h : MitsuiLower T id atTop)
    (hi : ∀ n, Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑(T n))
    (hp : ∀ n, ∀ p ∈ T n, Prime (Ideal.span {p}) ∧
      (Ideal.absNorm (Ideal.span {p}) : ℝ) ∈ Set.Icc
        (3/4 * (n : ℝ)^dK) (5/4 * (n : ℝ)^dK)) (r : ℕ) :
    ∀ᶠ P : ℕ in atTop, ∀ (R : Finset (𝓞 K)),
    (∀ y ∈ R, Prime (Ideal.span {y}) ∧
      3/4 * (P : ℝ)^dK ≤ (Ideal.absNorm (Ideal.span {y}) : ℝ)) →
    ∀ (m : ℕ) {α : Type} (j : α → ℕ), Function.Injective j →
    (∀ i, bandIndex P ≤ j i ∧ j i ≤ r * bandIndex P) →
    ∃ U : AuxiliaryBands α (2^m) R,
      (∀ i, U.P i = T (2^j i)) ∧ (∀ i, bandIndex P ^ 3 ≤ (U.P i).card) ∧
      ∀ x, (Ideal.absNorm (U.ideal x) : ℝ) ≤ auxiliaryCeiling dK r P := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((many_auxiliary h).and (large_dyadic_norm (K := K)))
  filter_upwards [bandIndex_large.eventually (eventually_ge_atTop N),
    bandIndex_large.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ),
    auxiliaryCeiling_subpower dK r 2] with P hn hpos hP hbound R hr m α j hj hidx
  have hsize (i : α) : bandIndex P ^ 3 ≤ (T (2^j i)).card :=
    (Nat.pow_le_pow_left (hidx i).1 _).trans (hN _ (hn.trans (hidx i).1)).1
  have hsep : Function.Injective
      (fun x : Σ i, ↥(T (2^j i)) => Ideal.span ({x.2.val} : Set (𝓞 K))) := by
    rintro ⟨i,x⟩ ⟨k,y⟩ he
    obtain ⟨he',he''⟩ := dyadic_ideal_unique T hi hp (j i) (j k) x.val x.property y.val y.property he
    obtain rfl := hj he'
    exact congrArg (Sigma.mk i) (Subtype.ext he'')
  have hcap (i : α) (x : 𝓞 K) (hx : x ∈ T (2^j i)) :
      (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ auxiliaryCeiling dK r P := by
    refine (hp _ _ hx).2.2.trans ?_
    simp only [Nat.cast_pow,Nat.cast_ofNat,auxiliaryCeiling,← pow_mul]
    rw [pow_succ,mul_comm (j i),mul_assoc dK r]
    rw [mul_comm _ (2:ℝ)]
    exact mul_le_mul (by norm_num : (5/4:ℝ) ≤ 2)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left dK (hidx i).2))
      (by positivity) (by positivity)
  have ht (i : α) (x : 𝓞 K) (hx : x ∈ T (2^j i)) (y : 𝓞 K) (hy : y ∈ R) :
      IsCoprime (Ideal.span {x}) (Ideal.span {y}) := by
    refine prime_ideal_coprime (Ideal.isPrime_of_prime (hp _ _ hx).1) (hp _ _ hx).1.ne_zero
      (Ideal.isPrime_of_prime (hr _ hy).1) (hr _ hy).1.ne_zero ?_
    intro he
    have h₁ := hcap i x hx
    rw [he] at h₁
    have hpow : (P:ℝ) ≤ (P:ℝ)^dK := by
      simpa only [pow_one] using pow_le_pow_right₀ (Nat.one_le_cast.mpr hP)
        (show 1 ≤ dK from Module.finrank_pos)
    nlinarith only [hbound,hpow,(hr _ hy).2,h₁,sq_nonneg (auxiliaryCeiling dK r P)]
  refine ⟨⟨fun i => T (2^j i),fun i => Finset.card_pos.mp
    ((pow_pos hpos _).trans_le (hsize i)),fun i p hx => (hp _ _ hx).1,hsep,?_,?_,ht⟩,
    fun _ => rfl,hsize,fun x => hcap x.1 x.2.val x.2.property⟩
  · intro i x hx y hy
    unfold OrdinaryLaw.mass
    linarith only [(hp _ _ hx).2.1,(hp _ _ hy).2.2,
      show (0:ℝ) ≤ ((2^j i : ℕ):ℝ)^dK by positivity]
  intro i x hx
  apply dyadic_prime_coprime m (Ideal.isPrime_of_prime (hp _ _ hx).1)
  exact_mod_cast ((hN _ (hn.trans (hidx i).1)).2.trans_le (hp _ _ hx).2.1)

end SarnakK.OrdinaryLaw
