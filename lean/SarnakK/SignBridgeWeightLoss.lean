module

public import SarnakK.SignBridgeAnchors

/-!
# Comparing anchor weights to the natural density of an ideal
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

def weightLoss (k : ℕ) : ℝ := 2 * 50^k

theorem weightLoss_pos (k : ℕ) : 0 < weightLoss k := by unfold weightLoss; positivity

theorem weight_bound {N P d X Y : ℝ} (k : ℕ) (hN : 0 < N) (hd : 0 < d)
    (hY : 0 < Y) (hP : P^k ≤ 2*d) (hx : (N/2)^k ≤ X*d) (hy : Y*d ≤ (5*N)^k) :
    P^k / N^k ≤ weightLoss k * (X / Y^2) := by
  have hX : 0 ≤ X := nonneg_of_mul_nonneg_left (le_trans (by positivity) hx) hd
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_of_mul_le_mul_right ?_ hd
  calc
    _ ≤ 2*d * Y^2 * d := by gcongr
    _ = 2 * (Y*d)^2 := by ring
    _ ≤ 2 * ((5*N)^k)^2 := by gcongr
    _ = weightLoss k * (N/2)^k * N^k := by
      rw [weightLoss,← pow_mul,mul_comm k,pow_mul,mul_assoc,← mul_pow,
        mul_assoc,← mul_pow]
      congr 2
      ring
    _ ≤ weightLoss k * (X*d) * N^k := by have := weightLoss_pos k; gcongr
    _ = _ := by ring

def normalization (k s : ℕ) (C : ℝ) : ℝ :=
  2 * (C^k)^(s+1) * (weightLoss k)^s * 4^k

theorem normalization_pos (k s : ℕ) {C : ℝ} (hC : 0 < C) :
    0 < normalization k s C := by
  have := weightLoss_pos k
  unfold normalization
  positivity

theorem normalize {N P d R C a w : ℝ} (k s : ℕ)
    (hN : 0 < N) (hP : 0 < P) (hd : 0 < d) (hC : 0 < C) (ha : 0 ≤ a)
    (hp : P^k ≤ 2*d) (hw : P^k / N^k ≤ weightLoss k * w)
    (hs : (N/(C*P))^(k*(s+1)) * a ≤ R / d) :
    a ≤ normalization k s C * (w^s * R / (4*N)^k) := by
  have hR : 0 ≤ R := by
    rw [le_div_iff₀ hd] at hs
    exact le_trans (by positivity) hs
  have hu : a ≤ ((C*P)/N)^(k*(s+1)) * (R/d) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ ((C*P)/N)^(k*(s+1))))
    rw [← mul_assoc,← mul_pow,div_mul_div_cancel₀ hN.ne',div_self (by positivity),
      one_pow,one_mul]
  refine le_of_mul_le_mul_right ?_ (pow_pos hP k)
  calc
    _ ≤ a * (2*d) := mul_le_mul_of_nonneg_left hp ha
    _ ≤ ((C*P)/N)^(k*(s+1)) * (R/d) * (2*d) := by gcongr
    _ = 2 * (C^k)^(s+1) * (P^k / N^k)^s * R / N^k * P^k := by
      have hr : (C*P/N)^k = C^k * (P^k/N^k) := by rw [div_pow,mul_pow,mul_div_assoc]
      rw [pow_mul,hr,mul_pow,pow_succ (P^k/N^k)]
      field_simp
    _ ≤ 2 * (C^k)^(s+1) * (weightLoss k * w)^s * R / N^k * P^k := by gcongr
    _ = _ := by
      rw [normalization,mul_pow,mul_pow]
      field_simp



open NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {C : Type} [AddCommGroup C] [Fintype C] {π : 𝓞 K →+ C}
variable {e : Coordinates K} {D P N : ℕ}

theorem SectionAt.step_weight (s : SectionAt e π D) (hN : 0 < N) (hD : 4*D ≤ N)
    (hP : (P:ℝ)^dK ≤ 2 * Fintype.card C) :
    (P:ℝ)^dK / (N:ℝ)^dK ≤ weightLoss dK *
      stepWeight (draw e (show 0 < 4*N by omega) π) (net e N π).card := by
  rw [stepWeight,draw_card]
  have hm : (N:ℝ)/2 ≤ ((N-2*D:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show N ≤ (N-2*D)*2 by omega)
  have hn : 0 < (net e (4*N) π).card := Finset.card_pos.mpr (net_nonempty _ (by omega) _)
  refine weight_bound _ (by positivity) (by positivity) (by positivity) hP ?_ ?_
  · refine (pow_le_pow_left₀ (by positivity) hm _).trans ?_
    exact_mod_cast s.card_lower (show N-2*D+2*D ≤ N by omega)
  · have hc := (s.card_upper (4*N)).trans
      (Nat.pow_le_pow_left (show 4*N+2*D ≤ 5*N by omega) _)
    exact_mod_cast hc


end SarnakK.DifferenceLaw
