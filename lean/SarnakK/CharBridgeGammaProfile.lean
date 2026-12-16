module

public import SarnakK.CharBridgeGamma

/-! # The full archimedean Gamma profile with variable infinity type -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Complex

/-- The radial exponents are in the local normalized absolute values.
At a real place only the parity of the integer is used. -/
structure InfinityType (K : Type) [Field K] [NumberField K] where
  τ : InfinitePlace K → ℝ
  m : InfinitePlace K → ℤ

namespace InfinityType

variable (P : InfinityType K)

def offset (v : InfinitePlace K) : ℝ :=
  if v.IsReal then (((P.m v).natAbs % 2 : ℕ) : ℝ) else ((P.m v).natAbs : ℝ) / 2

def argument (v : InfinitePlace K) (s : ℂ) : ℂ :=
  s + (P.τ v : ℂ) * I + P.offset v

def factor (v : InfinitePlace K) (s : ℂ) : ℂ :=
  if v.IsReal then Gammaℝ (P.argument v s) else Gammaℂ (P.argument v s)

def profile (s : ℂ) : ℂ := ∏ v, P.factor v s

def Bounded (M : ℝ) : Prop := ∀ v, |P.τ v| ≤ M ∧ |P.offset v| ≤ M

theorem Bounded.argument_le {P : InfinityType K} {M : ℝ} (h : P.Bounded M)
    (v : InfinitePlace K) {s : ℂ} (hs : s.re = -3/2) :
    ‖P.argument v s‖ + 3 ≤ 2*(3+M+|s.im|) := by
  have h₀ := norm_le_abs_re_add_abs_im s
  rw [hs, abs_of_neg (by norm_num : (-3:ℝ)/2 < 0)] at h₀
  unfold argument
  have h₁ := norm_add_le s ((P.τ v:ℂ)*I)
  rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs] at h₁
  have h₂ := norm_add_le (s+(P.τ v:ℂ)*I) (P.offset v:ℂ)
  rw [norm_real,Real.norm_eq_abs] at h₂
  linarith [(h v).1,(h v).2,abs_nonneg s.im]

theorem Bounded.factor_le {P : InfinityType K} {M : ℝ} (h : P.Bounded M)
    (v : InfinitePlace K) {s : ℂ} (hs : s.re = -3/2) :
    ‖P.factor v (s+4) / P.factor v s‖ ≤ (2*(3+M+|s.im|))^(2*v.mult) := by
  have he : P.argument v (s+4) = P.argument v s + 4 := by unfold argument; ring
  have ha := h.argument_le v hs
  unfold factor
  rw [he]
  by_cases hv : v.IsReal
  · have hm : v.mult = 1 := InfinitePlace.mult_isReal ⟨v,hv⟩
    rw [ite_eq_left hv,ite_eq_left hv,hm,mul_one]
    exact (gammaR_four _).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  · have hm : v.mult = 2 := InfinitePlace.mult_isComplex ⟨v,by simpa using hv⟩
    rw [ite_eq_right hv,ite_eq_right hv,hm]
    exact (gammaC_four _).trans (pow_le_pow_left₀ (by positivity) ha _)

theorem Bounded.profile_le {P : InfinityType K} {M : ℝ} (h : P.Bounded M)
    {s : ℂ} (hs : s.re = -3/2) :
    ‖P.profile (s+4) / P.profile s‖ ≤ (2*(3+M+|s.im|))^(2*dK) := by
  rw [profile, profile, ← Finset.prod_div_distrib, norm_prod, ← InfinitePlace.sum_mult_eq,
    Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => h.factor_le v hs)

end InfinityType

end SarnakK.Hecke