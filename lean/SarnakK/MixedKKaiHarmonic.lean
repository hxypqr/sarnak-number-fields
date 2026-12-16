module

public import SarnakK.MixedKKaiGram

/-!
# Extraction of many large values in harmonic ideal measure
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

def harmonic (S : Finset IdlK) (t : IdlK → ℝ) := ∑ I ∈ S, t I / weight I

def total (S : Finset IdlK) := harmonic S (fun _ => 1)

theorem split_le (K : Type) [Field K] [NumberField K] :
    ∀ᶠ N : ℕ in atTop, (splitAt K N)^2 ≤ ceilingNorm K N := by
  have hd : 0 < (Module.finrank ℚ K:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (rpow_gap (show
      (Module.finrank ℚ K:ℝ)/3 < (Module.finrank ℚ K:ℝ)/2 by linarith) 2)]
    with N hN hg
  have h₀ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ := Real.one_le_rpow h₀ (show 0 ≤ (Module.finrank ℚ K:ℝ)/3 by positivity)
  have hU := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
  have hU' : (splitAt K N:ℝ) ≤ (N:ℝ)^((Module.finrank ℚ K:ℝ)/2) := by
    unfold splitAt
    linarith
  have h := pow_le_pow_left₀ (by positivity) hU' 2
  rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_natCast] at h
  unfold ceilingNorm
  exact (show (splitAt K N)^2 ≤ N^(Module.finrank ℚ K) by exact_mod_cast h).trans
    (Nat.pow_le_pow_right hN (by omega))

theorem total_mono {S T : Finset IdlK} (h : S ⊆ T) : total S ≤ total T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ =>
    div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem total_bound (K : Type) [Field K] [NumberField K] :
    ∀ᶠ N : ℕ in atTop, total (window K (ceilingNorm K N)) ≤ Real.log (N:ℝ)^3 := by
  filter_upwards [moments_ceiling K 0] with N h
  norm_num at h
  simpa only [total,harmonic,one_div] using h

theorem harmonic_bound {S : Finset IdlK} {t : IdlK → ℝ} {B : ℝ}
    (h : ∀ I ∈ S, t I ≤ B) : harmonic S t ≤ B * total S := by
  unfold total harmonic
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I hi => ?_
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (h I hi) (Nat.cast_nonneg _)

theorem harmonic_tail {S : Finset IdlK} {t : IdlK → ℝ} {B : ℝ}
    (h : ∀ I ∈ S, t I ≤ B) (ε : ℝ) (hε : 0 ≤ ε) :
    harmonic S t ≤ B * total (S.filter (fun I => ε < t I)) + ε * total S := by
  unfold total harmonic
  rw [Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun I hi => ?_
  have hw : 0 ≤ weight I := Nat.cast_nonneg _
  rw [← mul_div_assoc,mul_one]
  split
  · rw [← mul_div_assoc,mul_one]
    exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right (h I hi) hw) (div_nonneg hε hw)
  · next hn =>
    rw [mul_zero,zero_add]
    exact div_le_div_of_nonneg_right (le_of_not_gt hn) hw

theorem harmonic_large (K : Type) [Field K] [NumberField K] {u v : ℝ}
    (hu : 0 < u) (huv : u < v) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ S ⊆ window K (ceilingNorm K N),
      ∀ t : Ideal (𝓞 K) → ℝ, (∀ I ∈ S, t I ≤ Real.log (N:ℝ)^k) →
        saving N u < harmonic S t →
        saving N v < total (S.filter (fun I => saving N v < t I)) := by
  filter_upwards [saving_once hu huv k,saving_once hu huv 3,total_bound K,
    logN_tendsto.eventually (eventually_ge_atTop 0)] with N ha hb ht hl S hs t hB h
  by_contra! hn
  have hl₁ := (mul_le_mul_of_nonneg_left hn (pow_nonneg hl k)).trans ha
  have hl₂ := (mul_le_mul_of_nonneg_right ((total_mono hs).trans ht)
    (saving_pos N v).le).trans hb
  rw [mul_comm] at hl₂
  have hl₃ := harmonic_tail hB _ (saving_pos N v).le
  exact h.not_ge (hl₃.trans ((add_le_add hl₁ hl₂).trans (by linarith [saving_pos N u])))

end SarnakK.PrimeClasses.Kai.Vaughan
