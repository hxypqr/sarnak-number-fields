module

public import SarnakK.SignBridgeFour
public import SarnakK.SignBridgePad

/-!
# Two coupled dyadic levels with a uniformly valid word index
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical BigOperators

variable {D P i : ℕ}

structure DyadicPair (D P i : ℕ) where
  small : ℕ
  j : ℕ
  eq : paddedSide P = 2^i * small
  larger : 2^i * paddedSide P = 2^(i - bandIndex P) * (2^bandIndex P * paddedSide P)
  pos : 0 < small
  lower : P ≤ 2^(2*D*bandIndex P) * small
  power : ((j:ℝ)+1)^7 ≤ ((2^i : ℕ):ℝ)
  fits : ((j:ℝ)+1)^7 ≤ (paddedSide P:ℝ)
  le : i ≤ j
  log : Real.log (paddedSide P) ≤ 4*((j:ℝ)+1)
  top : 2^bandIndex P * paddedSide P ≤ P^2
  small_pow : ∃ m : ℕ, small = 2^m
  small_fits : ((j:ℝ)+1)^7 ≤ (small:ℝ)
  small_log : Real.log small ≤ 4*((j:ℝ)+1)
  shift : ((j:ℝ)+1)^7 ≤ ((2^(i-bandIndex P) : ℕ):ℝ)
  top_fits : ((j:ℝ)+1)^7 ≤ ((2^bandIndex P*paddedSide P:ℕ):ℝ)
  top_log : Real.log ((2^bandIndex P*paddedSide P:ℕ):ℝ) ≤ 4*((j:ℝ)+1)
  raised : 2^i * paddedSide P ≤ P^2
  start : 2*bandIndex P ≤ i
  stop : i ≤ 2*D*bandIndex P

theorem dyadic_power_bound :
    ∀ᶠ P : ℕ in atTop, (((Nat.log 2 P + 1 : ℕ):ℝ)+1)^7 ≤ ((2^bandIndex P : ℕ):ℝ) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 14
    (show (1:ℝ)<2 by norm_num)).const_mul (5^7)
  rw [mul_zero] at h
  filter_upwards [bandIndex_large.eventually (h.eventually (gt_mem_nhds zero_lt_one)),
    bandIndex_large.eventually (eventually_ge_atTop 1)] with P hP hl
  change (5:ℝ)^7 * ((bandIndex P : ℝ)^14 / 2^bandIndex P) < 1 at hP
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hP
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have hl' : 1 ≤ (bandIndex P:ℝ) := by exact_mod_cast hl
  have ht : (Nat.log 2 P:ℝ) + 1 ≤ ((bandIndex P:ℝ)+1)^2 := by
    exact_mod_cast (show Nat.log 2 P + 1 ≤ (bandIndex P + 1)^2 from Nat.lt_succ_sqrt' _)
  rw [Nat.cast_add,Nat.cast_one]
  have hx : (Nat.log 2 P:ℝ) + 1 + 1 ≤ 5 * (bandIndex P:ℝ)^2 := by nlinarith
  refine (pow_le_pow_left₀ (by positivity) hx 7).trans ?_
  rw [mul_pow,← pow_mul]
  exact hP.le

theorem dyadic_log_le {m j : ℕ} (hm : m ≤ 2*j) :
    Real.log ((2^m : ℕ):ℝ) ≤ 4*((j:ℝ)+1) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have h : (m:ℝ) ≤ 2*j := by exact_mod_cast hm
  have h₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m : 0 ≤ (m:ℝ)),
    Nat.cast_nonneg (α := ℝ) j]

set_option maxHeartbeats 1400000 in
theorem dyadic_pair (D : ℕ) (hd : 1 < D) :
    ∀ᶠ P : ℕ in atTop, ∀ i : ↥(candidateRange D P), Nonempty (DyadicPair D P i.val) := by
  filter_upwards [dyadic_power_bound,eventually_gt_atTop (0:ℕ),
    bandIndex_large.eventually (eventually_ge_atTop (4*D))] with P hb hp hl i
  obtain ⟨hstart,hstop⟩ := Finset.mem_Ico.mp i.property
  rw [← mul_assoc,mul_comm D 2] at hstop
  let l := bandIndex P
  let j := Nat.log 2 P + 1
  let m := j - i.val
  have h₂ : 2 * i.val ≤ Nat.log 2 P := by
    have he : 2 * i.val ≤ (4*D)*l := by
      rw [show (4*D)*l = 2 * (2*D*l) by ring]
      exact Nat.mul_le_mul_left _ hstop.le
    exact he.trans ((Nat.mul_le_mul_right l hl).trans (Nat.sqrt_le (Nat.log 2 P)))
  have hil : l ≤ i.val := by omega
  have him : i.val ≤ m := by omega
  have hij : i.val ≤ j := by omega
  have h_eq : paddedSide P = 2^i.val * 2^m := by
    rw [← pow_add,Nat.add_sub_of_le hij]
    rfl
  have hb' (k : ℕ) (hk : l ≤ k) : ((j:ℝ)+1)^7 ≤ ((2^k : ℕ):ℝ) :=
    hb.trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hk))
  have hn : 2^i.val * paddedSide P ≤ P^2 := by
    refine (Nat.mul_le_mul_left _ (paddedSide_le hp)).trans ?_
    rw [← mul_assoc,← pow_succ,sq]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by omega : i.val + 1 ≤ Nat.log 2 P)).trans (Nat.pow_log_le_self _ hp.ne'))
  have ht : 2^l * paddedSide P = 2^(l+j) := by rw [pow_add]; rfl
  refine ⟨⟨2^m,j,h_eq,?_,by positivity,?_,hb' _ hil,hb' j (hil.trans hij),hij,
    dyadic_log_le (m := j) (by omega),?_,⟨m,rfl⟩,hb' m (hil.trans him),
    dyadic_log_le (by omega),hb' _ (by omega),?_,?_,hn,hstart,hstop.le⟩⟩
  · rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hil]
  · refine (paddedSide_ge P).trans ?_
    rw [h_eq]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hstop.le)
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hil)).trans hn
  · rw [ht]
    exact hb' _ (by omega)
  · rw [ht]
    exact dyadic_log_le (by omega)

end SarnakK.WeightedDescent.Harmonic
