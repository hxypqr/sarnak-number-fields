module

public import SarnakK.LawEntropyPrice
public import SarnakK.SeedRadius
public import SarnakK.SeedRoom

/-!
# Paying for the new residue record at every stage

The stage rate grows by 13/10. The lower bound for the logarithm of
the volume doubles at each transition. Thus the single initial seed
allowance suffices throughout the run.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw.EntropyGrid
open NumberField Hecke Seed CellLaw EntropyScale Filter Topology
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ}
local notation "dK" => Module.finrank ℚ K

theorem scale_mul (K : Type) [Field K] [NumberField K] (a b : ℕ) :
    scale K (a*b) = scale K a ^ b := by
  rw [scale,pow_mul,Nat.cast_pow]
  rfl

theorem scale_radius (K : Type) [Field K] [NumberField K] (m : ℕ) :
    (((radius m)^2 : ℕ):ℝ)^(Module.finrank ℚ K) = scale K (4*m^5) := by
  rw [Nat.cast_pow,← pow_mul,Nat.mul_comm 2,pow_mul,radius_real_pow,
    show 4*m^5 = 2*m^5*2 by ring,scale_mul]
  rfl

theorem Chain.room (B : Chain P G u) {m : ℕ} (hm : 2 ≤ m) (hb : B.first = 64*m^5)
    (j : ℕ) : Real.exp (8 * (m:ℝ)^2 * (2:ℝ)^j) ≤
      B.lo j * (((radius m)^2 : ℕ):ℝ)^dK := by
  have he : Real.exp (8 * (m:ℝ)^2) ≤ scale K (2*m^5) := by
    rw [show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
    exact allowance_norm K hm
  rw [mul_comm _ ((2:ℝ)^j),← Nat.cast_ofNat (n := 2),← Nat.cast_pow,Real.exp_nat_mul]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le he _).trans ?_
  rw [← scale_mul,scale_radius,lo,← scale_add,hb,show 64*m^5 / 2 = 32*m^5 by omega]
  apply (scale_strict K).monotone
  calc
    _ = m^5 * (2 * 2^j) := by ring
    _ ≤ m^5 * (32*(2^j-1)+4) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

private theorem rate_aux {a m g b : ℝ} (j : ℕ)
    (ha : a ≤ m^2) (hg : g ≤ m^2) (hb : b ≤ 3*m^2) :
    a + b + 3 * (g * (13/10:ℝ)^j)/2 ≤ 8*m^2 * 2^j := by
  have h₁ : g * (13/10:ℝ)^j ≤ m^2 * 2^j := mul_le_mul hg
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (sq_nonneg _)
  have h₂ : m^2 ≤ m^2 * 2^j := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by norm_num))
  linarith only [h₁,h₂,ha,hb,sq_nonneg m]

theorem rates (K : Type) [Field K] [NumberField K] :
    ∀ᶠ n : ℕ in atTop, ∀ {A : BallSupply K} {C L : ℕ} {P : Source A} {G : Mesh K C L},
    ∀ B : Chain P G n, B.first = initial n → B.Cheap →
      ∀ M g : ℝ, 1 ≤ M → M ≤ allowance (2^n) → g ≤ (((2^n:ℕ):ℝ)^2) →
      ∀ j < depth n, residueFactor K * (B.plan M g).cap j * Real.exp (3*(B.plan M g).g j/2) ≤
        B.lo j * (((radius (2^n))^2 : ℕ):ℝ)^(Module.finrank ℚ K) := by
  filter_upwards [power_two 1 18,power_two (Real.log (residueFactor K)) 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1818:ℝ)),
    eventually_ge_atTop (1:ℕ)] with n h₁ h₂ hn hn'
  intro A C L P G B hB h M g hM hM' hg j hj
  let m := (2:ℕ)^n
  have hm : 2 ≤ m := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn')
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₂ : (2:ℝ)^n ≤ (m:ℝ)^2 := by
    have h : (2:ℝ)^n = m := by simp [m]
    rw [h]
    exact le_self_pow₀ (by linarith : (1:ℝ) ≤ m) (by decide)
  rw [one_mul] at h₁
  rw [pow_zero,mul_one] at h₂
  have hp := zero_lt_one.trans_le hM
  have hb : 0 < (B.plan M g).cap j := mul_pos hp (Finset.prod_pos
    fun i _ => pow_pos (zero_lt_one.trans_le (B.price_one i)) _)
  have hr : 0 < residueFactor K := residueFactor_pos
  refine le_trans ?_ (B.room hm hB j)
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity)
    (Real.exp_pos _).ne',Real.log_mul hr.ne' hb.ne',Real.log_exp]
  refine rate_aux j (h₂.trans hm₂) hg ?_
  have ht : Real.log M ≤ (m:ℝ)^2 := (Real.log_le_iff_le_exp hp).mpr hM'
  exact (h.cap hn hp j hj.le (g := g)).trans (by linarith only [ht,h₁.trans hm₂])

end SarnakK.OrdinaryLaw.EntropyGrid
