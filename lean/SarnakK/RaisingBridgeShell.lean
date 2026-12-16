module

public import SarnakK.RaisingBridgeRadius
public import SarnakK.RaisingBridgeSmoothMark

/-!
# Reciprocal mass of the transition shell

The logarithmic and reciprocal weights need not be proportional.
A comparison over pairs of prime elements gives a common constant
for every subset of a fixed prime ball.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke
local notation "V" => mixedEmbedding.mixedSpace K

variable {A : BallSupply K} {n : ℕ}

theorem window_norms (A : BallSupply K) (hn : 4 ≤ n) {p q : 𝓞 K}
    (hp : p ∈ A.T n) (hq : q ∈ A.T n) :
    2 ≤ ‖normN p‖ ∧ ‖normN q‖ ≤ 2 * ‖normN p‖ := by
  have hm : 4 ≤ (n:ℝ)^dK :=
    le_trans (show (4:ℝ) ≤ n by exact_mod_cast hn)
      (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)) (Module.finrank_pos.ne'))
  rw [normN,normN,Complex.norm_natCast,Complex.norm_natCast]
  constructor <;> linarith only [hm,(A.bounds _ p hp).2.1,(A.bounds _ q hq).2.2]

theorem log_mass_pair (A : BallSupply K) (hn : 4 ≤ n) {p q : 𝓞 K}
    (hp : p ∈ A.T n) (hq : q ∈ A.T n) :
    1 / ‖normN p‖ * Real.log ‖normN q‖ ≤
      4 * (1 / ‖normN q‖ * Real.log ‖normN p‖) := by
  obtain ⟨hp',hboth⟩ := window_norms A hn hp hq
  have hp₁ : 1 < ‖normN p‖ := by linarith only [hp']
  have hq₀ : 0 < ‖normN q‖ := by linarith only [(window_norms A hn hq hp).1]
  have hp₀ := zero_lt_one.trans hp₁
  have hl : Real.log ‖normN q‖ ≤ 2 * Real.log ‖normN p‖ := by
    have h := Real.log_le_log hq₀
      (hboth.trans (mul_le_mul_of_nonneg_right hp' hp₀.le))
    rw [← sq,Real.log_pow] at h
    norm_num at h
    exact h
  rw [one_div,one_div,← div_eq_inv_mul,← div_eq_inv_mul,← mul_div_assoc,
    div_le_div_iff₀ hp₀ hq₀]
  exact (mul_le_mul hl hboth hq₀.le (mul_nonneg (by norm_num) (Real.log_pos hp₁).le)).trans_eq
    (by ring)

theorem shell_mass (A : BallSupply K) (hn : 4 ≤ n) (hne : (A.T n).Nonempty)
    {P : Finset (𝓞 K)} (hs : P ⊆ A.T n) {ε : ℝ}
    (hl : primeLogSum P ≤ ε/4 * primeLogSum (A.T n)) :
    realMass P ≤ ε * realMass (A.T n) := by
  have ht : 0 < primeLogSum (A.T n) :=
    Finset.sum_pos (fun p hp => Real.log_pos (by linarith only [(window_norms A hn hp hp).1])) hne
  have hm : 0 ≤ realMass (A.T n) := Finset.sum_nonneg fun _ _ => by positivity
  apply le_of_mul_le_mul_right _ ht
  calc
    _ = ∑ p ∈ P, ∑ q ∈ A.T n, 1 / ‖normN p‖ * Real.log ‖normN q‖ := by
      simp only [primeLogSum,realMass,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ p ∈ P, ∑ q ∈ A.T n, 4 * (1 / ‖normN q‖ * Real.log ‖normN p‖) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => log_mass_pair A hn (hs hp) hq
    _ = 4 * (realMass (A.T n) * primeLogSum P) := by
      simp only [← Finset.mul_sum,← Finset.sum_mul,realMass,primeLogSum]
    _ ≤ 4 * (realMass (A.T n) * (ε/4 * primeLogSum (A.T n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hm) (by norm_num)
    _ = _ := by ring

theorem RegularLogBall.smooth (h : RegularLogBall A) {ε : ℝ} (he : 0 < ε) :
    ∃ w : ContDiffBump (1 : V), w.rOut < A.r ∧ ∀ᶠ u : ℕ in atTop,
      0 < smoothMass A w u ∧
      realMass (A.T (2^u)) - smoothMass A w u ≤ ε * realMass (A.T (2^u)) := by
  obtain ⟨H,hr,hs⟩ := h (ε/4) (by positivity)
  obtain ⟨r,hr₁,hr₂⟩ := exists_between hr
  let w : ContDiffBump (1 : V) := ⟨H.r,r,H.pos,hr₁⟩
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  obtain ⟨_,_,hn⟩ := H.dyadic_lower
  refine ⟨w,hr₂,?_⟩
  filter_upwards [hpow.eventually hs,hpow.eventually (eventually_ge_atTop 4),hn]
    with u ht hu h₀
  have hi := smoothMass_inner (A := A) (H := H) (w := w) hr₂ le_rfl u
  have hsub := A.subball H hr.le (2^u)
  have hpos := realMass_pos h₀.1 (fun p hp => (H.bounds _ p hp).1)
  refine ⟨hpos.trans_le hi,?_⟩
  have hm := shell_mass A hu (h₀.1.mono hsub) Finset.sdiff_subset ht
  have hadd : realMass (A.T (2^u) \ H.T (2^u)) + realMass (H.T (2^u)) =
      realMass (A.T (2^u)) := Finset.sum_sdiff hsub
  linarith only [hi,hm,hadd]

end SarnakK.PrimeTransfer
