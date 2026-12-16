module

public import SarnakK.MixedKKaiLoss

/-!
# A coefficient-free alternative for large prime correlations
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

def LargeFirst (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (b : ℝ) :=
  ∃ j < ceilingNorm K N, saving N b < firstMass e N W j

def LargeSecond (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (b : ℝ) :=
  saving N b < secondMass e N W

theorem alternative (e : Coordinates K) {u v : ℝ} (hu : 0 < u)
    (hu' : u < 1/20) (huv : u < v) :
    ∀ᶠ N : ℕ in atTop, ∀ W : 𝓞 K → ℂ, (∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) →
      saving N u < ‖pairing e N (remainder N) W‖ →
      LargeFirst e N W v ∨ LargeSecond e N W v := by
  obtain ⟨k,hk⟩ := test_decompose e
  filter_upwards [hk,bilateral e k,ceiling_bound e,log_ceiling (K:=K),
    saving_once hu huv k,saving_once hu huv 2,saving_pow hu huv ((k*2+3+9)*2) 4,
    saving_gap hu hu',eventually_ge_atTop 1,logN_tendsto.eventually (eventually_ge_atTop 0)]
    with N h₀ hB hc hh h₁ h₂ h₃ h₄ hn hl W hW hlarge
  obtain ⟨a,l,t,ha,ht,happrox⟩ := h₀
  by_contra! h
  have hf : ∀ j < ceilingNorm K N, firstMass e N W j ≤ saving N v := by
    intro j hj
    exact le_of_not_gt fun h' => h.1 ⟨j,hj,h'⟩
  have hs : secondMass e N W ≤ saving N v := le_of_not_gt h.2
  have hp : 0 < ceilingNorm K N := one_le_pow₀ hn
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ ceilingNorm K N by exact_mod_cast hp)
  have hlog' : Real.log (ceilingNorm K N:ℝ) ≤ Real.log (N:ℝ)^2 := by linarith
  have ht₁ := (log_bound hc hf).trans
    ((mul_le_mul_of_nonneg_right hlog' (saving_pos N v).le).trans h₂)
  have ht₂ := (ordinary_bound e ha W).trans
    ((mul_le_mul_of_nonneg_left (hf 0 hp) (pow_nonneg hl _)).trans h₁)
  have ht₃ : ‖pairing e N (secondSum N l t) W‖ ≤ saving N u / 5 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by have := saving_pos N u; positivity)
    exact (hB l t ht W).trans
      ((mul_le_mul_of_nonneg_left hs (pow_nonneg hl _)).trans h₃)
  have ht₄ : 2 * Real.exp (-(level N (1/20))) ≤ 2 * (saving N u / 5) :=
    mul_le_mul_of_nonneg_left h₄ (by norm_num)
  exact (not_lt_of_ge ((happrox W hW).trans
    ((add_le_add ht₄ (add_le_add (add_le_add ht₁ ht₂) ht₃)).trans_eq (by ring)))) hlarge

end SarnakK.PrimeClasses.Kai.Vaughan
