module

public import SarnakK.RaisingBridgeNilReduction

/-!
# Polynomial control of the second-moment factor

The upper label index is at most a fixed multiple of the primary
index. The same initial budget pays for both inverse masses.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open Hecke
variable {A : BallSupply K} {P : Finset (𝓞 K)} {a b B J i u H D R : ℕ}
    {L X β c : ℝ} {e : Coordinates K}

theorem primary_eventually {p : ℕ → Prop} (ha : 0 < a) (h : ∀ᶠ i in atTop, p i) :
    ∀ᶠ X : ℝ in atTop, ∀ {b B J i u H : ℕ}, MarkedWindow a b B J i u H X → p i := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop ((2^(2^(a*n+1) : ℕ) : ℕ) : ℝ)] with X hx
  intro b B J i u H hw
  exact hn i (hw.primary_index ha hx)

theorem MarkedWindow.upper_index (hw : MarkedWindow a b B J i u H X) :
    u ≤ i*a*B := by
  have h : 0 ≤ Real.log X := (by positivity : 0 ≤ (2^i:ℝ)^2).trans hw.small_upper
  have he := hw.large_upper.trans (pow_le_pow_left₀ h hw.small_lower B)
  rw [← pow_mul,← pow_mul,← mul_assoc] at he
  exact (pow_le_pow_iff_right₀ (by norm_num : 1 < (2:ℝ))).mp he

theorem MarkedWindow.second_factor (hw : MarkedWindow a b B J i u H X)
    (hx : 1 < Real.log X) (hp : P ⊆ A.T (2^i))
    (hm : 1 ≤ (Real.log (Real.log X))^5 * realMass P)
    {m : ℝ} (hm' : 0 < m) (hq : m/((u:ℝ)+1) ≤ realMass (A.T (2^u)))
    (hD : (2:ℝ) ≤ D) (ha : (a:ℝ) ≤ D) (hJ : (J:ℝ) ≤ D) (hi : (i:ℝ)+1 ≤ D)
    (hle : ((a:ℝ)*B+1)/m ≤ D) :
    markSecond A P J u ≤ (D:ℝ)^(12*J+3) := by
  have hd : (1:ℝ) ≤ D := by linarith
  have h₀ := zero_lt_one.trans_le hd
  obtain ⟨hn,hinv⟩ := hw.primary_mass hx hp hm
  have hmp := realMass_pos hn (primary_prime hp)
  have hl : (realMass P)⁻¹ ≤ (D:ℝ)^10 := by
    refine hinv.trans ((pow_le_pow_left₀ (by positivity) (mul_le_mul ha hi
      (by positivity) h₀.le) 5).trans_eq ?_)
    ring
  have hu : 1 + J/realMass P ≤ (D:ℝ)^12 := by
    rw [div_eq_mul_inv]
    refine (add_le_add (one_le_pow₀ (n := 11) hd)
      (mul_le_mul hJ hl (by positivity) h₀.le)).trans ?_
    rw [← pow_succ',← two_mul,pow_succ' _ 11]
    exact mul_le_mul_of_nonneg_right hD (by positivity)
  have hq' : (u:ℝ)+1 ≤ (((a:ℝ)*B+1)*D) := by
    have ht : (u:ℝ) ≤ i*(a:ℝ)*B := by exact_mod_cast hw.upper_index
    have hi' : (i:ℝ) ≤ D := by linarith
    linarith only [hd,ht,mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ (a:ℝ)*B)]
  have hv : 1/realMass (A.T (2^u)) ≤ (D:ℝ)^2 := by
    refine (div_le_div_of_nonneg_left zero_le_one (by positivity) hq).trans ?_
    rw [one_div,inv_div,div_le_iff₀ hm']
    rw [div_le_iff₀ hm'] at hle
    exact hq'.trans ((mul_le_mul_of_nonneg_right hle h₀.le).trans_eq (by ring))
  have hw' : 1+1/realMass (A.T (2^u)) ≤ (D:ℝ)^3 := by
    refine (add_le_add (one_le_pow₀ (n := 2) hd) hv).trans ?_
    rw [← two_mul,pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right hD (by positivity)
  have hq₀ : 0 < realMass (A.T (2^u)) := lt_of_lt_of_le (by positivity) hq
  rw [markSecond,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  refine le_trans ?_ (le_self_pow₀ (one_le_pow₀ hd) (by decide : 2 ≠ 0))
  rw [pow_add,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hu _) hw' (by positivity) (by positivity)

theorem second_factor_bound (A : BallSupply K) (ha : 0 < a) (hb : 1 < b) (B J : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → markSecond A P J u ≤ (D:ℝ)^(12*J+3) := by
  obtain ⟨m,hm,h⟩ := A.dyadic_lower
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hi := (eventually_ge_atTop (N+a+J+2)).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (((a:ℝ)*B+1)/m)))
  filter_upwards [primary_eventually ha hi,Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop (1:ℝ))] with X hx hlog
  intro i u H hw P hp hm' D hD
  obtain ⟨hi,hi'⟩ := hx hw
  have hs := hw.separated hb hlog
  have hu := (hN u (by omega)).2
  exact hw.second_factor hlog hp hm' hm hu (by exact_mod_cast (show 2 ≤ D by omega))
    (Nat.cast_le.mpr (by omega)) (Nat.cast_le.mpr (by omega))
    (by exact_mod_cast hD) (hi'.trans (Nat.cast_le.mpr (by omega)))

end SarnakK.PrimeTransfer
