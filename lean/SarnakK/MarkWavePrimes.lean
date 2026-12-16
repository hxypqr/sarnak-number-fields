module

public import SarnakK.MarkWaveRepresentatives
public import SarnakK.MarkWaveSieve
public import SarnakK.TimedBoxMass

/-!
# Common smoothing law for all prime directions

A fixed positive proportion of the smoothing box can be removed
as a complete section for each product quotient. Both the radius
coefficient and the contraction factor are independent of the
prime set and of its dyadic scale.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem box_bound (e : Coordinates K) {C x : ℝ} (hc : 0 ≤ C) (hx : 1 ≤ x) :
    ((centredBox e (C*x)).card : ℝ) ≤ (2*C+1)^dK * x^dK := by
  have hx' := zero_le_one.trans hx
  rw [centredBox_card,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [Nat.floor_le (mul_nonneg hc hx'),hx]

def directions (P : Finset (𝓞 K)) (d : ↥P) : 𝓞 K →+ PrimeAlphabet P d :=
  (latticeClass d.val).toAddMonoidHom

variable {A : BallSupply K} {i : ℕ} {ξ c : ℝ} {P : Finset (𝓞 K)}

theorem prime_count (e : Coordinates K) (A : BallSupply K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {i : ℕ} {ξ c : ℝ} {P : Finset (𝓞 K)}, A.Cell i ξ c P →
      (Fintype.card ↥P:ℝ) ≤ L * ((2^i:ℕ):ℝ)^dK := by
  obtain ⟨C,hC,ht⟩ := primes_raw e A
  refine ⟨(2*C+1)^dK,one_le_pow₀ (by linarith only [hC]),?_⟩
  intro i ξ c P h
  have hs : P ⊆ centredBox e (C*((2^i:ℕ):ℝ)) :=
    fun p hp => (raw_centred e (by positivity) _).mpr (ht _ p (h.1 hp))
  rw [Fintype.card_coe]
  exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (box_bound e hC.le
    (by exact_mod_cast (show 1 ≤ (2:ℕ)^i from Nat.succ_le_iff.mpr (by positivity))))

theorem pair_size [∀ d, Fintype (PrimeAlphabet P d)] (h : A.Cell i ξ c P)
    (d j : ↥P) : (((2^i:ℕ):ℝ)^dK)^2 ≤ 2 *
      (Fintype.card (PrimeAlphabet P d × PrimeAlphabet P j):ℝ) := by
  rw [Fintype.card_prod,ideal_quotient_card,ideal_quotient_card,Nat.cast_mul]
  have hh := mul_le_mul (A.bounds _ _ (h.1 d.property)).2.1
    (A.bounds _ _ (h.1 j.property)).2.1 (by positivity) (by positivity)
  linarith only [hh,sq_nonneg (((2^i:ℕ):ℝ)^dK)]

theorem prime_mix (e : Coordinates K) :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ {A : BallSupply K} {i : ℕ} {ξ c : ℝ} {P : Finset (𝓞 K)}
      [∀ d, Fintype (PrimeAlphabet P d)], A.Cell i ξ c P →
        PairMix (centredBox e (C*((2^i:ℕ):ℝ)^2)) (directions P) θ := by
  obtain ⟨C,hC,hm⟩ := multiplier_bound e
  let L : ℝ := (2*C^2+1)^dK
  have hL : 1 ≤ L := one_le_pow₀ (by linarith only [sq_nonneg C])
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hL' : 1 ≤ 2*L := by linarith only [hL]
  have ht := (inv_le_one_of_one_le₀ hL')
  refine ⟨C^2,1 - (2*L)⁻¹,sq_nonneg _,sub_nonneg.mpr ht,sub_lt_self _ (by positivity),?_⟩
  intro A i ξ c P _ H
  let n : ℝ := ((2^i:ℕ):ℝ)
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ (2:ℕ)^i from Nat.succ_le_iff.mpr (by positivity))
  let B := centredBox e (C^2*n^2)
  have hb : B.Nonempty := ⟨0,(raw_centred e (by positivity) 0).mpr (by
    rw [map_zero,norm_zero]
    positivity)⟩
  refine ⟨hb,sub_nonneg.mpr ht,?_⟩
  intro d j hd
  constructor
  · obtain ⟨s,hs,he⟩ := pair_section (prime_sign (H.prime _ d.property)).1
      (prime_sign (H.prime _ j.property)).1 (distinct_prime_ideals H.prime H.inj hd)
      (hm _ _ _ (H.1 d.property)) (hm _ _ _ (H.1 j.property))
    rw [mul_pow] at hs
    exact ⟨s,hs,he⟩
  · have h₁ : (B.card:ℝ) ≤ L*(n^dK)^2 := by
      rw [← pow_mul,mul_comm dK,pow_mul]
      exact box_bound e (sq_nonneg C) (one_le_pow₀ hn)
    have h₂ : (B.card:ℝ) ≤ (2*L) *
        Fintype.card (PrimeAlphabet P d × PrimeAlphabet P j) := by
      rw [mul_comm (2:ℝ),mul_assoc]
      exact h₁.trans (mul_le_mul_of_nonneg_left (pair_size H d j) hp.le)
    rw [sub_mul,one_mul]
    exact sub_le_sub_left ((inv_mul_le_iff₀ (by positivity : 0 < 2*L)).mpr h₂) _

end SarnakK.PrimeTransfer.MarkWave
