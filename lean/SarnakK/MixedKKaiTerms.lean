module

public import SarnakK.MixedKKaiCoefficients
public import SarnakK.MixedKKaiWord
public import SarnakK.IdealPair

/-!
# The Type I and Type II sums on integral boxes

The Type II sum uses all ideal factorizations of the principal ideal.
Neither factor is required to be principal.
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

def splitAt (K : Type) [Field K] [NumberField K] (N : ℕ) :=
  ⌈(N:ℝ)^((Module.finrank ℚ K:ℝ)/3)⌉₊

def ceilingNorm (K : Type) [Field K] [NumberField K] (N : ℕ) :=
  N^(Module.finrank ℚ K+1)

def firstSum (N : ℕ) (a : IdlK → ℝ) (x : 𝓞 K) : ℝ :=
  if x = 0 then 0 else
    ∑ I ∈ window K ((splitAt K N)^2), if I ∣ Ideal.span {x} then a I else 0

def secondSum (N : ℕ) (l t : IdlK → ℝ) (x : 𝓞 K) : ℝ :=
  if x = 0 then 0 else dconv (ceilingNorm K N) l t (Ideal.span {x})

def logPart (N : ℕ) (x : 𝓞 K) :=
  firstSum N (low (splitAt K N) mu) x * logNorm (Ideal.span {x})

def tiny (N : ℕ) (x : 𝓞 K) : ℝ :=
  if (Ideal.span {x}).absNorm ≤ splitAt K N then principalMangoldt x else 0

def shortAlpha (N : ℕ) (I : IdlK) : ℝ :=
  if I ∈ window K (ceilingNorm K N) then alpha (ceilingNorm K N) (splitAt K N) I else 0

def Tail (N k : ℕ) (l t : IdlK → ℝ) : Prop :=
  ∀ I ∈ window K (ceilingNorm K N),
    (I.absNorm ≤ splitAt K N → l I = 0 ∧ t I = 0) ∧
      |l I| ≤ Real.log (N:ℝ)^k ∧ |t I| ≤ (divisors I).card

def Short (N k : ℕ) (a : IdlK → ℝ) : Prop :=
  ∀ I ∈ window K ((splitAt K N)^2), |a I| ≤ Real.log (N:ℝ)^k

theorem ceiling_bound (e : Coordinates K) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ centredBox e N, (Ideal.span {x}).absNorm ≤ ceilingNorm K N := by
  obtain ⟨C,_,hC⟩ := coordinate_norm_cap e
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)]
    with N hN x hx
  have hn := hC N (by positivity) x (by
    intro i
    have hi := (mem_centredBox e N x).mp hx i
    rw [Nat.floor_natCast] at hi
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hi)
  have hh := hn.trans (mul_le_mul_of_nonneg_right hN (by positivity))
  rw [← pow_succ'] at hh
  exact_mod_cast hh

theorem log_ceiling :
    ∀ᶠ N : ℕ in atTop, 2 * Real.log (ceilingNorm K N:ℝ) ≤ Real.log (N:ℝ)^2 := by
  filter_upwards [logN_tendsto.eventually (eventually_ge_atTop
    (2*((dK:ℝ)+1)))] with N h
  rw [ceilingNorm,Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
  have hl : 0 ≤ Real.log (N:ℝ) := (by positivity : 0 ≤ 2*((dK:ℝ)+1)).trans h
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h hl).trans_eq (sq _).symm)

theorem short_alpha_le (h : 2 * Real.log (ceilingNorm K N:ℝ) ≤ Real.log (N:ℝ)^2)
    (I : IdlK) : |shortAlpha N I| ≤ Real.log (N:ℝ)^2 := by
  unfold shortAlpha
  split
  · next hi => exact (alpha_le hi _).trans h
  rw [abs_zero]
  exact sq_nonneg _

theorem tail_bound (h : 2 * Real.log (ceilingNorm K N:ℝ) ≤ Real.log (N:ℝ)^2) :
    Tail (K:=K) N 2 (high (splitAt K N) lambda) (divisorMean (high (splitAt K N) mu)) := by
  intro I hI
  refine ⟨fun hs => ⟨ite_eq_right (not_lt.mpr hs),high_mean_zero (mem_window.mp hI).1 hs⟩,
    (high_lambda_le _ hI).trans ?_,high_mean_le _ _⟩
  linarith [sq_nonneg (Real.log (N:ℝ))]

theorem exact_terms {x : 𝓞 K} (hX : (Ideal.span {x}).absNorm ≤ ceilingNorm K N) :
    principalMangoldt x = tiny N x + logPart N x - firstSum N (shortAlpha N) x +
      secondSum N (high (splitAt K N) lambda) (divisorMean (high (splitAt K N) mu)) x := by
  by_cases hx : x = 0
  · simp [hx,tiny,principalMangoldt,logPart,firstSum,secondSum]
  let C := Ideal.span {x}
  let X := ceilingNorm K N
  let U := splitAt K N
  have hc : C ∈ window K X := mem_window.mpr ⟨mt Ideal.span_singleton_eq_bot.mp hx,hX⟩
  have hμ : divisorMean (low U mu) C = firstSum N (low U mu) x := by
    rw [sum_on_support hc (low U mu) (U:=U) (fun I hi => ite_eq_right
      (show ¬ I.absNorm ≤ U from not_le.mpr ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt hi))),
      firstSum,ite_eq_right hx]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hd : I ∣ C
    · simp only [C] at hd
      rw [ite_eq_left hd,ite_eq_left hd,ite_eq_left (window_dvd hc hd)]
    rw [ite_eq_right hd,ite_eq_right hd]
  have hα : divisorMean (alpha X U) C = firstSum N (shortAlpha N) x := by
    rw [sum_on_support hc _ (U:=U) (fun _ hi => alpha_support hi X),firstSum,ite_eq_right hx]
    rfl
  have he := principal_identity hx hX U
  dsimp only at he
  rw [hμ,hα] at he
  rw [secondSum,ite_eq_right hx]
  exact he

end SarnakK.PrimeClasses.Kai.Vaughan
