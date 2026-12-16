module

public import SarnakK.LawEntropyAllowance

/-!
# Simultaneous choice of the numerical parameters of the run

The seed is indexed by n with m = 2^n. Its rate and cap may depend on
the chosen approximant. Only the lower quadratic coefficient of the
rate and the fixed geometry constant enter the threshold on n.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw.EntropyGrid
open NumberField Hecke Seed CellLaw EntropyScale Filter Topology
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K}
local notation "dK" => Module.finrank ℚ K

theorem radius_lower {m : ℕ} (hm : 1 ≤ m) :
    (m:ℝ) ≤ (((radius m)^2 : ℕ):ℝ) := by
  have h₁ : m ≤ 2 * m^5 := (le_self_pow₀ hm (by decide : 5 ≠ (0:ℕ))).trans
    (Nat.le_mul_of_pos_left _ (by decide))
  have h : m ≤ radius m := h₁.trans Nat.lt_two_pow_self.le
  exact Nat.cast_le.mpr (h.trans (le_self_pow₀ (hm.trans h) (by decide)))

theorem scale_lower (K : Type) [Field K] [NumberField K] {m : ℕ} (hm : 1 ≤ m) :
    (m:ℝ) ≤ scale K (m^5) := by
  exact Nat.cast_le.mpr ((le_self_pow₀ hm (by decide : 5 ≠ (0:ℕ))).trans
    (Nat.lt_pow_self (base_gt K)).le)

theorem width_room (d : ℕ) {c : ℝ} (hc : 2 ≤ c) :
    ∀ᶠ n : ℕ in atTop, 8 * (c+3) ≤ (((radius (2^n))^2 : ℕ):ℝ) / 2 * (theta d n - 1) := by
  filter_upwards [power_two (16*(c+3)*(1+4*(d:ℝ))*101) 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with n hn h
  have hm : 1 ≤ (2:ℕ)^n := one_le_pow₀ (by decide)
  have hu := zero_lt_one.trans_le (stages h)
  rw [pow_one] at hn
  have hr : (2:ℝ)^n ≤ (((radius (2^n))^2 : ℕ):ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using radius_lower hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr ?_ :
    1 / ((1+4*(d:ℝ))*depth n) ≤ theta d n - 1) (by positivity))
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hn,hr,mul_le_mul_of_nonneg_left (depth_le h)
      (by positivity : 0 ≤ 16*(c+3)*(1+4*(d:ℝ)))]
  · exact Real.add_one_le_exp _

theorem separation_room (K : Type) [Field K] [NumberField K] {c : ℝ} (hc : 2 ≤ c) :
    ∀ᶠ n : ℕ in atTop, c * (2 * (((radius (2^n))^2 : ℕ):ℝ)+1)^(Module.finrank ℚ K) ≤
      scale K (initial n/2) := by
  let d := Module.finrank ℚ K
  filter_upwards [power_two (c*3^d) 0] with n hn
  let m := (2:ℕ)^n
  have hm : 1 ≤ m := one_le_pow₀ (by decide)
  have hr : 1 ≤ (((radius m)^2 : ℕ):ℝ) :=
    (by exact_mod_cast hm : (1:ℝ) ≤ m).trans (radius_lower hm)
  have h : c * 3^d ≤ scale K (m^5) := by
    rw [pow_zero,mul_one] at hn
    exact hn.trans (by simpa only [m,Nat.cast_pow,Nat.cast_ofNat] using scale_lower K hm)
  calc
    _ ≤ c * (3 * (((radius m)^2 : ℕ):ℝ))^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (by linarith)
    _ = c * 3^d * scale K (4*m^5) := by
      rw [mul_pow,← mul_assoc]
      exact congrArg (c * 3^d * ·) (scale_radius K m)
    _ ≤ scale K (m^5) * scale K (4*m^5) := mul_le_mul_of_nonneg_right h (scale_pos _ _).le
    _ ≤ _ := by
      rw [← scale_add]
      apply (scale_strict K).monotone
      change _ ≤ 64*m^5/2
      omega

theorem fits (P : Source A) (C : ℕ) {c α : ℝ} (hc : 2 ≤ c) (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Mesh K C (meshSize dK c n)},
    ∀ B : Chain P G n, B.first = initial n →
    ∀ M g : ℝ, 1 ≤ M → M ≤ allowance (2^n) → α*(n:ℝ)^2 ≤ g → g ≤ (((2^n:ℕ):ℝ)^2) →
      B.Fits M g c (((radius (2^n))^2 : ℕ):ℝ) := by
  have hc₀ : 0 ≤ c := by linarith
  filter_upwards [width_room dK hc,separation_room K hc,thin K,cheap P C hc₀,rates K,
    tendsto_natCast_atTop_atTop.eventually (prices K hα),power_two (1+residueFactor K) 0]
    with n hw hs ht hcheap hr ha hres
  intro G B hB M g hM hM' hg hg'
  have h := hcheap B hB
  have hm : 1 ≤ (2:ℕ)^n := one_le_pow₀ (by decide)
  have hq : 1+residueFactor K ≤ scale K B.first := by
    rw [pow_zero,mul_one] at hres
    rw [hB]
    refine hres.trans (le_trans ?_ ((scale_strict K).monotone
      (Nat.le_mul_of_pos_left (((2:ℕ)^n)^5) (by decide : 0 < 64))))
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using scale_lower K hm
  rw [← hB] at hs
  exact ⟨ht B,le_rfl,hw,fun j _ => B.range_lo j,fun j _ => B.range_hi j,
    fun j _ => B.charge hq j,fun j _ => B.period j,
    fun j _ => B.separate hc₀ (by positivity) hs j,ha B h M g hg,hr B hB h M g hM hM' hg'⟩

end SarnakK.OrdinaryLaw.EntropyGrid
