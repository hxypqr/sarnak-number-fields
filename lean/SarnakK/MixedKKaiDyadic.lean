module

public import SarnakK.MixedKKaiHarmonic

/-!
# Pigeonholing a dyadic family of ideals with positive relative density
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

def binIndex (I : IdlK) := Nat.log 2 I.absNorm

theorem binIndex_bound {I : Ideal (𝓞 K)} (hi : I ≠ 0) :
    2^binIndex I ≤ I.absNorm ∧ I.absNorm < 2 * 2^binIndex I := by
  exact ⟨Nat.pow_log_le_self 2 (norm_pos hi).ne',by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _⟩

theorem log_range (K : Type) [Field K] [NumberField K] :
    ∀ᶠ N : ℕ in atTop, ((Nat.log 2 (ceilingNorm K N)+1:ℕ):ℝ) ≤
      Real.log (N:ℝ)^3 := by
  filter_upwards [logN_tendsto.eventually (eventually_ge_atTop 2),
    log_ceiling (K:=K),eventually_ge_atTop 1] with N hL h hN
  have hn : 1 ≤ ceilingNorm K N := one_le_pow₀ hN
  have hp := Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp hn)
  have hc := Real.log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr hp)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hc
  have hx : (Nat.log 2 (ceilingNorm K N):ℝ) * (1/2) ≤
      (Nat.log 2 (ceilingNorm K N):ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
  rw [Nat.cast_add,Nat.cast_one]
  nlinarith [sq_nonneg (Real.log (N:ℝ)),pow_le_pow_left₀ (by norm_num) hL 2]

theorem total_card {S : Finset IdlK} {D : ℝ} (hd : 0 < D)
    (h : ∀ I ∈ S, D ≤ weight I) : total S * D ≤ (S.card:ℝ) := by
  unfold total harmonic
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) fun I hi => ?_) (by simp)
  rw [div_mul_eq_mul_div,one_mul]
  exact (div_le_one (hd.trans_le (h I hi))).mpr (h I hi)

theorem dyadic (K : Type) [Field K] [NumberField K] {u v : ℝ}
    (hu : 0 < u) (huv : u < v) :
    ∀ᶠ N : ℕ in atTop, ∀ S ⊆ window K (ceilingNorm K N),
      saving N u < total S →
        ∃ D : ℕ, 0 < D ∧ ∃ F ⊆ S, saving N v * D < (F.card:ℝ) ∧
          ∀ I ∈ F, D ≤ Ideal.absNorm I ∧ Ideal.absNorm I < 2*D := by
  filter_upwards [saving_once hu huv 3,log_range K] with N h hr S hs hS
  let T := Finset.range (Nat.log 2 (ceilingNorm K N)+1)
  let A (j : ℕ) := S.filter fun I => binIndex I = j
  have hm : ∀ I ∈ S, binIndex I ∈ T := by
    intro I hi
    obtain ⟨hi',hi''⟩ := mem_window.mp (hs hi)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le (by decide) ((binIndex_bound hi').1.trans hi'')))
  have he : ∑ j ∈ T, total (A j) = total S :=
    Finset.sum_fiberwise_of_maps_to hm (fun I => 1 / weight I)
  have hex : ∃ j ∈ T, saving N v < total (A j) := by
    by_contra! hn
    have hh := Finset.sum_le_sum hn
    rw [he,Finset.sum_const,nsmul_eq_mul] at hh
    have hc : (T.card:ℝ) ≤ Real.log (N:ℝ)^3 := by simpa only [T,Finset.card_range] using hr
    exact hS.not_ge (hh.trans ((mul_le_mul_of_nonneg_right hc (saving_pos N v).le).trans
      (h.trans (by linarith [saving_pos N u]))))
  obtain ⟨j,_,hj⟩ := hex
  have hb : ∀ I ∈ A j, 2^j ≤ I.absNorm ∧ I.absNorm < 2*2^j := by
    intro I hi
    obtain ⟨hi',he⟩ := Finset.mem_filter.mp hi
    rw [← he]
    exact binIndex_bound (mem_window.mp (hs hi')).1
  have hp : (0:ℝ) < ((2^j:ℕ):ℝ) := by positivity
  refine ⟨2^j,by positivity,A j,Finset.filter_subset _ _,?_,hb⟩
  exact (mul_lt_mul_of_pos_right hj hp).trans_le
    (total_card hp (fun I hi => Nat.cast_le.mpr (hb I hi).1))

end SarnakK.PrimeClasses.Kai.Vaughan
