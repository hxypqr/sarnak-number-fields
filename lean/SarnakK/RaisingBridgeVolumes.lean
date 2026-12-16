module

public import SarnakK.RaisingBridgeBalance
public import SarnakK.RaisingBridgeFrame

/-!
# Bounds at the scale of the prime volume

For the information estimate the overlap parameter is allowed to
grow like the prime volume divided by the seventh power of the
dyadic index. The relative harmonic error is charged at the full
squared sup norm of a sparse push.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


theorem overlap_at_scale {d : ℕ} {x n h c : ℝ}
    (hd : 0 < d) (hx : 1 ≤ x) (hn : x^7 ≤ n) (hh : x^7 ≤ h) (hc : 0 ≤ c) :
    (4*n/h)^d + c ≤ (4^d+c)*n^d/x^7 := by
  have hx' := zero_lt_one.trans_le hx
  have h₁ := one_le_pow₀ (n := 7) hx
  have hh₀ := h₁.trans hh
  have hn₀ := h₁.trans hn
  have hh' : x^7 ≤ h^d := hh.trans (le_self_pow₀ hh₀ hd.ne')
  have hn' : x^7 ≤ n^d := hn.trans (le_self_pow₀ hn₀ hd.ne')
  rw [div_pow,mul_pow,add_mul,add_div]
  exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hh')
    ((le_div_iff₀ (by positivity : 0 < x^7)).mpr (mul_le_mul_of_nonneg_left hn' hc))

theorem variation_at_scale {d : ℕ} {x n Y E s S H : ℝ}
    (hx : 1 ≤ x) (hn : x^7 ≤ n) (hY : n^(2*d+1) ≤ Y)
    (hE : 0 ≤ E) (hs : 0 ≤ s) (hs' : s ≤ S) :
    E/Y * s * ((2*n)^d*H)^2 ≤ E*S*(2^d*H)^2 / x := by
  have hx' := zero_lt_one.trans_le hx
  have hxn := (le_self_pow₀ hx (by decide : 7 ≠ 0)).trans hn
  have hn' := hx'.trans_le hxn
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hs₀ := hs.trans hs'
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (div_le_div_of_nonneg_left hE (by positivity) hY) hs' hs (by positivity))
      (sq_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (by positivity) hx' hxn)
  rw [mul_pow 2 n,pow_succ,mul_comm 2 d,pow_mul]
  field_simp

theorem dyadic_dominates (k : ℕ) :
    ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^k ≤ ((2^i : ℕ) : ℝ) := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1:ℝ) < 2 by norm_num)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [(tendsto_order.mp ht).2 _ (show (0:ℝ) < 1/2 by norm_num)] with i hi
  change ((i+1 : ℕ) : ℝ)^k / (2:ℝ)^(i+1) < 1/2 at hi
  rw [Nat.cast_add,Nat.cast_one,div_lt_iff₀ (by positivity),pow_succ] at hi
  rw [Nat.cast_pow,Nat.cast_ofNat]
  linarith only [hi]

end SarnakK.PrimeTransfer
