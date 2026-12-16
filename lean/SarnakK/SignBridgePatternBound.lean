module

public import SarnakK.SignBridgePatternSum
public import SarnakK.LatticeMean

/-!
# From an ordinary prime pattern to a slice average on the original box
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {j N m s P : ℕ} {f : 𝓞 K → ℂ} {A : Finset (𝓞 K)}

def weighted (A B : Finset (𝓞 K)) (j : ℕ) (c : Finset (Fin s) → ℤ) (f : 𝓞 K → ℂ) : ℂ :=
  ∑ α ∈ A, (principalMangoldt α:ℂ) * ∑ x ∈ B, pattern c f (j • α) x

def Estimates (e : Coordinates K) (A : Finset (𝓞 K)) (M P k s : ℕ) (ε L : ℝ) : Prop :=
  ∀ c : Finset (Fin s) → ℤ, Function.Injective c → c ∅ = 0 → (∀ ω, (c ω).natAbs ≤ k) →
    ∀ f : 𝓞 K → ℂ, (∀ x, ‖f x‖ ≤ 1) → (∀ x, x ∉ cube e M → f x = 0) →
    ‖weighted A (cube e M) 1 c f‖ ≤
      (ε + L * complexBoxUniformity (cube e M) (2^s) f ^ (2^(2^s):ℕ)) *
        (P:ℝ)^dK * (M:ℝ)^dK

theorem weighted_sum (hj : 0 < j) (hN : N ≤ j*m)
    [Fintype (LatticeClass (j:𝓞 K))] {c : Finset (Fin s) → ℤ} (hc : c ∅ = 0)
    (hf : ∀ x, x ∉ cube e N → f x = 0) :
    weighted A (cube e N) j c f =
      ∑ r, weighted A (cube e (2*m)) 1 c (quotientWord e N j m f r) := by
  unfold weighted
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => by
    rw [pattern_residues hj hN hc α hf]
    simp only [one_smul,Finset.mul_sum]

set_option maxHeartbeats 800000 in
theorem Estimates.apply (hj : 0 < j) (hm : 0 < m) (hN : N ≤ j*m)
    [Fintype (LatticeClass (j:𝓞 K))] {k : ℕ} {ε L : ℝ}
    (he : Estimates e A (2*m) P k s ε L) (hL : 0 ≤ L)
    {c : Finset (Fin s) → ℤ} (hi : Function.Injective c) (hc : c ∅ = 0)
    (hk : ∀ ω, (c ω).natAbs ≤ k) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hf : ∀ x, x ∉ cube e N → f x = 0) :
    ‖weighted A (cube e N) j c f‖ ≤
      (ε + L * sliceAverage (cube e N) (j:𝓞 K) (2^s) f) * (P:ℝ)^dK *
        ((j:ℝ)*(2*m))^dK := by
  rw [weighted_sum hj hN hc hf]
  let U (r : LatticeClass (j:𝓞 K)) := complexBoxUniformity
    (sliceSupport (cube e N) (j:𝓞 K) r) (2^s)
    (fun x => f (slicePoint (cube e N) (j:𝓞 K) r x)) ^ (2^(2^s) : ℕ)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun r =>
    (ε + L*U r) * (P:ℝ)^dK * (((2*m:ℕ):ℝ))^dK) ?_).trans_eq ?_)
  · intro r _
    refine (he _ hi hc hk _ (fun x => hu _) (quotient_zero hj hN hf r)).trans ?_
    have ht : complexBoxUniformity (cube e (2*m)) (2^s) (quotientWord e N j m f r) ^
        (2^(2^s):ℕ) ≤ U r := by
      unfold U
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^s ≠ 0 by positivity)
      rw [hn]
      exact quotient_power hj hm hN hf r n
    gcongr
    exact ht
  · have hn : 0 < (j:ℝ) := by positivity
    change _ = (ε + L * (𝔼 r, U r)) * (P:ℝ)^dK * ((j:ℝ)*(2*m))^dK
    simp only [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,← Finset.mul_sum,Fintype.expect_eq_sum_div_card,
      ideal_quotient_card,Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank,
      Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    field_simp

end SarnakK.PrimeTransfer.MarkWave.Short
