module

public import SarnakK.PrimeOnlyLimit
public import SarnakK.IdealPair
public import SarnakK.CubeCount

/-!
# From a prime count in a fixed window to the scale of the record

The numerical input from the prime element theorem is a lower count.
The norm bounds, the enclosure of the window and the separation of
associates come from the choice of window and are separate hypotheses.
-/

@[expose] public section
namespace SarnakK
open Filter Topology
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {α : Type} {l : Filter α}
    {P H : α → ℕ} {T A : α → Finset (𝓞 K)}

/-- The lower bound to be supplied by the prime element theorem after
specializing it to a fixed positive-volume window. -/
def MitsuiLower (T : α → Finset (𝓞 K)) (P : α → ℕ) (l : Filter α) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in l,
    c * (P n : ℝ) ^ Module.finrank ℚ K / Real.log (P n : ℝ) ≤ (T n).card

/-- Distinct prime ideals suffice, including distinct ideals over the
same rational prime. -/
theorem principal_primes_coprime (S : Finset (𝓞 K))
    (hp : ∀ y ∈ S, Prime (Ideal.span ({y} : Set (𝓞 K))))
    (hd : Set.InjOn (fun y : 𝓞 K => Ideal.span ({y} : Set (𝓞 K))) ↑S) :
    Pairwise (fun i j : ↥S => IsCoprime (Ideal.span ({i.val} : Set (𝓞 K)))
      (Ideal.span ({j.val} : Set (𝓞 K)))) := by
  intro i j hij
  have hi := hp i.val i.property
  have hj := hp j.val j.property
  exact prime_ideal_coprime (Ideal.isPrime_of_prime hi) hi.ne_zero
    (Ideal.isPrime_of_prime hj) hj.ne_zero
    (fun h => hij (Subtype.ext (hd i.property j.property h)))

/-- The number of available prime elements diverges even in degree one. -/
theorem MitsuiLower.many (h : MitsuiLower T P l) (hp : Tendsto P l atTop) :
    Tendsto (fun n => Fintype.card ↥(T n)) l atTop := by
  obtain ⟨c, hc, hcount⟩ := h
  have ht : Tendsto (fun n => (P n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hp
  apply tendsto_atTop.2
  intro b
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_ge_atTop ((2 * (b : ℝ) / c) ^ 2)), hcount] with n h1 h2 h3
  have hP := zero_lt_one.trans h1
  have hs := Real.sqrt_pos.mpr hP
  have h4 : 2 * (b : ℝ) ≤ c * Real.sqrt (P n : ℝ) := by
    rw [mul_comm c, ← div_le_iff₀ hc]
    exact (Real.le_sqrt_of_sq_le h2)
  have hlog : Real.log (P n : ℝ) ≤ 2 * Real.sqrt (P n : ℝ) := by
    have hx := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt hP.le] at hx
    linarith only [hx]
  have hD : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hpow : (P n : ℝ) ≤ (P n : ℝ) ^ Module.finrank ℚ K := by
    simpa only [pow_one] using pow_le_pow_right₀ h1.le hD
  have hb : (b : ℝ) ≤ (T n).card := by
    refine le_trans ((le_div_iff₀ (Real.log_pos h1)).mpr ?_) h3
    calc
      _ ≤ (b : ℝ) * (2 * Real.sqrt (P n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
      _ = (2 * (b : ℝ)) * Real.sqrt (P n : ℝ) := by ring
      _ ≤ c * Real.sqrt (P n : ℝ) * Real.sqrt (P n : ℝ) :=
        mul_le_mul_of_nonneg_right h4 hs.le
      _ = c * (P n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hP.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hc.le
  rw [Fintype.card_coe]
  exact_mod_cast hb

/-- A lower norm bound of order P^D supplies the logarithmic factor in
the domination argument. Only the prime count uses Mitsui's theorem. -/
theorem primeScale_of_mitsui (e : Coordinates K) (hcount : MitsuiLower T P l)
    (hp : Tendsto P l atTop) {cH B : ℝ} (hcH : 0 < cH) (hB : 0 < B)
    (hbox : ∀ᶠ n in l, P n ≤ H n ∧ (H n : ℝ) ≤ cH * P n ∧ T n ⊆ A n ∧
      ∀ y ∈ A n, ∀ i, (e y i).natAbs < H n)
    (hprime : ∀ᶠ n in l, ∀ y ∈ T n, Prime (Ideal.span ({y} : Set (𝓞 K))))
    (hnorm : ∀ᶠ n in l, ∀ y ∈ T n, (P n : ℝ) ^ Module.finrank ℚ K / B ≤
      (Ideal.absNorm (Ideal.span ({y} : Set (𝓞 K))) : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, PrimeScale e (T n) (A n) (cube e (P n)) (H n)
      ((Module.finrank ℚ K : ℝ) / 2 * Real.log (P n : ℝ)) C := by
  obtain ⟨cT,hcT,hct⟩ := hcount
  let D := Module.finrank ℚ K
  let cN := (D : ℝ) / 2
  have hD : 0 < D := Module.finrank_pos
  have hcN : 0 < cN := by unfold cN; positivity
  let C := (cH ^ D) ^ 2 / (cT * cN)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have ht : Tendsto (fun n => (P n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hp
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [hct, hbox, hprime, hnorm, hp.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop (Real.log B / cN))] with n hn hg hp' hn' h1 h2
  obtain ⟨hPH,hH,hT,hA⟩ := hg
  have hP : 0 < P n := by omega
  have hP' : 0 < (P n : ℝ) := Nat.cast_pos.mpr hP
  have hL := Real.log_pos (show (1 : ℝ) < P n by exact_mod_cast h1)
  have hcard : 0 < (T n).card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hn)
  refine ⟨by omega,hA,?_,hT,hcard,?_,mul_pos hcN hL,hp',?_,?_⟩
  · intro x hx i
    have hi := (mem_cube_coords e _ _).mp hx i
    omega
  · rw [card_cube]
    positivity
  · intro y hy
    refine le_trans ?_ (Real.log_le_log (div_pos (pow_pos hP' _) hB) (hn' y hy))
    rw [Real.log_div (pow_pos hP' _).ne' hB.ne', Real.log_pow]
    have hb : Real.log B ≤ Real.log (P n : ℝ) * cN := (div_le_iff₀ hcN).mp h2
    change cN * Real.log (P n : ℝ) ≤ (D : ℝ) * Real.log (P n : ℝ) - Real.log B
    unfold cN at hb ⊢
    linarith only [hb]
  · rw [card_cube, Nat.cast_pow]
    have hm : cT * (P n : ℝ) ^ D ≤ ((T n).card : ℝ) * Real.log (P n : ℝ) :=
      (div_le_iff₀ hL).mp hn
    calc
      _ ≤ ((cH * (P n : ℝ)) ^ D) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) hH D) 2
      _ = C * ((cT * (P n : ℝ) ^ D) * ((P n : ℝ) ^ D * cN)) := by
        unfold C
        rw [mul_pow, div_mul_eq_mul_div, eq_div_iff (mul_pos hcT hcN).ne']
        ring
      _ ≤ C * ((((T n).card : ℝ) * Real.log (P n : ℝ)) * ((P n : ℝ) ^ D * cN)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) hC.le
      _ = _ := by
        change _ = C * (((T n).card : ℝ) * (P n : ℝ) ^ D * (cN * Real.log (P n : ℝ)))
        ring

end SarnakK
