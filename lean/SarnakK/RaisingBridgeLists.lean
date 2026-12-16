module

public import SarnakK.RaisingBridgeFrame

/-!
# Length of the rounded list and cardinality of its alphabet

If log h is at most a constant times the dyadic index, the required
sample size is at most linear in that index. A polynomial single-word
net therefore costs only a quadratic logarithm per prime direction.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Real

variable {x B η : ℝ} {h k m : ℕ} {T : Type} [Fintype T]

theorem list_length_at (e : Coordinates K) (hB : 0 ≤ B) (hη : 0 < η)
    {l : ℕ} (hl : 32 * (4 + dK * B) / η^2 < (l:ℝ)) :
    0 < l ∧ ∀ i h : ℕ, 0 < h → log h ≤ B*((i:ℝ)+1) →
      32 * log (4 * (cube e h).card) ≤ ((l*(i+1) : ℕ) : ℝ) * η^2 := by
  have hp : (0:ℝ) < l := lt_trans (by positivity) hl
  refine ⟨Nat.cast_pos.mp hp,?_⟩
  intro i h hh hlog
  have h₄ : log 4 ≤ 4 * ((i:ℝ)+1) :=
    (log_le_self (by norm_num : (0:ℝ) ≤ 4)).trans (le_mul_of_one_le_right
      (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  rw [card_cube,Nat.cast_pow,log_mul (by norm_num) (by positivity),log_pow,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have ht := mul_le_mul_of_nonneg_right ((div_lt_iff₀ (by positivity : 0 < η^2)).mp hl).le
    (show 0 ≤ (i:ℝ)+1 by positivity)
  linarith only [h₄,ht,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg dK : (0:ℝ) ≤ dK)]

theorem list_length (e : Coordinates K) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ l : ℕ, 0 < l ∧ ∀ i h : ℕ, 0 < h → log h ≤ B*((i:ℝ)+1) →
      32 * log (4 * (cube e h).card) ≤ ((l*(i+1) : ℕ) : ℝ) * η^2 := by
  obtain ⟨l,hl⟩ := exists_nat_gt (32 * (4 + dK * B) / η^2)
  exact ⟨l,list_length_at e hB hη hl⟩

theorem log_list_option [Nonempty T] {l i : ℕ}
    (hT : Fintype.card T ≤ h^k) (hlog : log h ≤ B*((i:ℝ)+1)) :
    log ((Fintype.card (Fin (l*(i+1)) → T) : ℝ)+1) ≤
      (1 + (l:ℝ)*k*B)*((i:ℝ)+1)^2 := by
  have hk : log (Fintype.card T) ≤ (k:ℝ)*(B*((i:ℝ)+1)) := by
    have h₁ := log_le_log (by positivity : 0 < (Fintype.card T : ℝ)) (Nat.cast_le.mpr hT)
    rw [Nat.cast_pow,log_pow] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  let J := Fin (l*(i+1)) → T
  have hJ : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  have ht : (Fintype.card J : ℝ)+1 ≤ 2 * Fintype.card J := by linarith only [hJ]
  refine (log_le_log (by positivity) ht).trans ?_
  unfold J
  rw [log_mul (by positivity) (by positivity),log_list_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have h₁ : 1 ≤ ((i:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  refine (add_le_add (h₂.trans h₁) (mul_le_mul_of_nonneg_left hk (by positivity))).trans_eq ?_
  ring

theorem log_prime_bound {i : ℕ} {p : 𝓞 K} (hp : Prime (Ideal.span {p}))
    (h : p ∈ annulus K 2 (2^i : ℕ)) : log (OrdinaryLaw.mass p) ≤ dK*((i:ℝ)+1) := by
  refine (log_le_log (OrdinaryLaw.mass_pos (prime_sign hp).1)
    (annular_mass (by norm_num) (by positivity) h).2).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_succ',log_pow,log_pow,Nat.cast_add,Nat.cast_one]
  have h₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h₂) (by positivity)

end SarnakK.PrimeTransfer
