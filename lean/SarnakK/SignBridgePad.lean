module

public import SarnakK.SignBridgeArithmetic
public import SarnakK.CubeCount

/-!
# Passing from an arbitrary prime scale to a dyadic alignment

Pad a word by zero to the next larger dyadic side, leaving the prime
labels and the sampling window unchanged. This costs at most twice
the side in each coordinate. No coprimality between the original
prime scale and the auxiliary bands is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField
open scoped Classical BigOperators NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def paddedSide (P : ℕ) : ℕ := 2^(Nat.log 2 P + 1)

theorem paddedSide_ge (P : ℕ) : P ≤ paddedSide P :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) P).le

theorem paddedSide_le {P : ℕ} (hp : 0 < P) : paddedSide P ≤ 2 * P := by
  rw [paddedSide,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hp.ne')

def padWord (e : Coordinates K) (P : ℕ) (φ : 𝓞 K → ℂ) (x : 𝓞 K) : ℂ :=
  if x ∈ cube e P then φ x else 0

theorem padWord_bounded (e : Coordinates K) (P : ℕ) {φ : 𝓞 K → ℂ}
    (h : ∀ x, ‖φ x‖ ≤ 1) (x : 𝓞 K) : ‖padWord e P φ x‖ ≤ 1 := by
  unfold padWord
  split
  · exact h x
  · simp

theorem markedSignSum_pad (e : Coordinates K) (T : Finset (𝓞 K)) {P : ℕ} (hp : 0 < P)
    (n : 𝓞 K) (φ : 𝓞 K → ℂ) :
    markedSignSum e T P n φ ≤
      2^dK * markedSignSum e T (paddedSide P) n (padWord e P φ) := by
  let F := fun i => (markAt T (n+i) : ℂ) * ((weight .liouville (n+i) : ℂ) * φ i)
  have hsub : cube e P ⊆ cube e (paddedSide P) := by
    intro x hx
    refine (mem_cube_coords e _ _).mpr fun j => ?_
    obtain ⟨hl,hu⟩ := (mem_cube_coords e _ _).mp hx j
    exact ⟨hl,hu.trans_le (Int.ofNat_le.mpr (paddedSide_ge _))⟩
  have hsum : (∑ i ∈ cube e (paddedSide P), (markAt T (n+i) : ℂ) *
      ((weight .liouville (n+i) : ℂ) * padWord e P φ i)) = ∑ i ∈ cube e P, F i := by
    rw [← Finset.sum_subset hsub (f := fun i => (markAt T (n+i) : ℂ) *
      ((weight .liouville (n+i) : ℂ) * padWord e P φ i)) (fun i _ hi => by simp [padWord,hi])]
    exact Finset.sum_congr rfl fun i hi => by simp only [padWord,hi,ite_true,F]
  have hH := hp.trans_le (paddedSide_ge P)
  rw [markedSignSum,markedSignSum,Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,
    hsum,norm_div,norm_div,Complex.norm_natCast,Complex.norm_natCast,card_cube,card_cube,
    Nat.cast_pow,Nat.cast_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : (paddedSide P : ℝ)^dK ≤ 2^dK * (P:ℝ)^dK := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast paddedSide_le hp) _
  exact (mul_le_mul_of_nonneg_left hc (norm_nonneg (∑ i ∈ cube e P, F i))).trans_eq
    (by ring)

end SarnakK.OrdinaryLaw
