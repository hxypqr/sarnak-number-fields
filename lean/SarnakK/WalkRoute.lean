module

public import SarnakK.WalkLength
public import SarnakK.WalkPrimes

/-!
# Counting walks and excluding prime divisors of terminal determinants
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open Filter NumberField PrimeTransfer Hecke ColourMatrix OrbitOrders
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


theorem label_room {L t N : ℝ} (hL : 8 ≤ L) (ht : 1 ≤ t*L) (hN : L^16 ≤ N) :
    8*L^7 ≤ t*N := by
  have hl : 1 ≤ L := by linarith
  have ht' := pos_of_mul_pos_left (zero_lt_one.trans_le ht) (zero_le_one.trans hl)
  calc
    _ ≤ L*L^7 := mul_le_mul_of_nonneg_right hL (by positivity)
    _ ≤ t*L*(L*L^7) := le_mul_of_one_le_left (by positivity) ht
    _ = t*L^9 := by ring
    _ ≤ t*N := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hl
      (by decide : 9 ≤ 16)).trans hN) ht'.le

set_option maxHeartbeats 1000000 in
theorem label_route {X t : ℝ} {m j ℓ : ℕ} {P S : Finset (𝓞 K)}
    (hX : 1 ≤ X) (hL : 8 ≤ Real.log X)
    (hd : (dK:ℝ) ≤ Real.log X) (hj : (j:ℝ) ≤ Real.log X)
    (ht : 1 ≤ t * Real.log X) (hN : (Real.log X)^16 ≤ (P.card:ℝ))
    (hS : (S.card:ℝ) ≤ X^m) (hℓ : 0 < ℓ)
    (hu : (ℓ:ℝ) ≤ (Real.log X)^2) (hw : X^m < (Real.log X)^ℓ) :
    Route P S t (X^j) ℓ := by
  let L := Real.log X
  let N : ℝ := P.card
  have hl : 1 ≤ L := by unfold L; linarith
  have hr : 8*L^7 ≤ t*N := label_room hL ht hN
  have hn : 1 ≤ N := (one_le_pow₀ hl).trans hN
  have he : 1 ≤ (ℓ:ℝ)*(dK:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hℓ)
      (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)))
  have hu' : (ℓ:ℝ)*(dK:ℝ) ≤ L^3 := by
    rw [pow_succ]
    exact mul_le_mul hu hd (by positivity) (by positivity)
  have hg : L*((ℓ:ℝ)*dK)^2 ≤ L^7 := by
    calc
      _ ≤ L*(L^3)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu' _)
        (by positivity)
      _ = _ := by ring
  have h₁ : L*((ℓ:ℝ)*dK)^2 ≤ t*N^2/4 := by
    have hc := mul_le_mul_of_nonneg_right hr (zero_le_one.trans hn)
    have h₂ := le_mul_of_one_le_right (show 0 ≤ L^7 by positivity) hn
    nlinarith only [hg,hc,h₂,show 0 ≤ L^7 by positivity]
  have h₂ : 2*↑ℓ*(dK:ℝ)*N ≤ t*N^2/4 := by
    have hp := hu'.trans (pow_le_pow_right₀ hl (by decide : 3 ≤ 7))
    have h₃ : 8*((ℓ:ℝ)*dK) ≤ t*N := by linarith only [hr,hp]
    linarith only [mul_le_mul_of_nonneg_right h₃ (zero_le_one.trans hn)]
  refine ⟨hℓ,one_le_pow₀ hX,⟨t*N^2/4,?_,?_,?_⟩,?_⟩
  · exact le_trans (by positivity) h₁
  · change t*N^2/4 + 2*↑ℓ*(dK:ℝ)*N ≤ t*N^2/2
    linarith only [h₂]
  · push_cast
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (hS.trans_lt hw) ?_) ?_
    · exact pow_pos (pow_pos (zero_lt_one.trans_le he) 2) ℓ
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₁ _
  have hlog : Real.log (X^j)/Real.log 2 ≤ 2*L^2 := by
    rw [Real.log_pow,div_le_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2)]
    have hp : (j:ℝ)*L ≤ L^2 := by rw [sq]; gcongr
    change (j:ℝ)*L ≤ _
    nlinarith only [hp,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sq_nonneg L)]
  have hr' : 8*(dK:ℝ)*(Real.log (X^j)/Real.log 2) ≤ t*N := by
    have hp : (dK:ℝ)*(2*L^2) ≤ L*(2*L^2) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    linarith only [hr,hp,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) dK),
      pow_le_pow_right₀ hl (by decide : 3 ≤ 6),show 2*L^6 ≤ L^7 by rw [show L^7 = L*L^6 by ring]; gcongr; exact (by unfold L; linarith)]
  change 2*(dK:ℝ)*(Real.log (X^j)/Real.log 2)*N ≤ t*N^2/4
  have hp := mul_le_mul_of_nonneg_right hr' (zero_le_one.trans hn)
  linarith only [hp]

end SarnakK.SimLift
