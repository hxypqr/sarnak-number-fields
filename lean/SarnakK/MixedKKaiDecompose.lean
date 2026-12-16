module

public import SarnakK.MixedKKaiTerms
public import SarnakK.KaiKSmallLambda
public import SarnakK.KaiKCramerVaughan

/-!
# A three-term approximation to the prime error

The Cramér estimate is absorbed in the ordinary Type I coefficient.
The discarded small prime powers and the truncation remainder are
controlled in normalized L¹ on the whole integral box.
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

def expansion (N : ℕ) (a l t : IdlK → ℝ) (x : 𝓞 K) :=
  logPart N x - firstSum N a x + secondSum N l t x

theorem first_add (N : ℕ) (a b : IdlK → ℝ) (x : 𝓞 K) :
    firstSum N (a+b) x = firstSum N a x + firstSum N b x := by
  by_cases hx : x = 0
  · simp [firstSum,hx]
  simp only [firstSum,ite_eq_right hx,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by split <;> simp

theorem short_cramer (e : Coordinates K) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ a : IdlK → ℝ, Short N k a ∧
      (𝔼 x ∈ centredBox e N, |primeModel K (cutoff N) x - firstSum N a x|) ≤
        Real.exp (-(level N (1/20))) := by
  obtain ⟨k,hk⟩ := cramer_vaughan e
  refine ⟨k,?_⟩
  filter_upwards [hk,logN_tendsto.eventually (eventually_ge_atTop 0)] with N h hL
  obtain ⟨F,α,hF,hα⟩ := h
  let a (I : IdlK) := if I ∈ F then α I else 0
  have hs : F ⊆ window K ((splitAt K N)^2) := by
    intro I hi
    refine mem_window.mpr ⟨?_,(hF I hi).2.1⟩
    exact mt Ideal.absNorm_eq_zero_iff.mpr (hF I hi).1.ne'
  refine ⟨a,?_,?_⟩
  · intro I _
    unfold a
    split
    · next hi => exact (hF I hi).2.2
    rw [abs_zero]
    exact pow_nonneg hL _
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) hα
  intro x _
  have he : firstSum N a x =
      if x = 0 then 0 else ∑ I ∈ F, if I ∣ Ideal.span {x} then α I else 0 := by
    rw [firstSum]
    split
    · rfl
    rw [← Finset.sum_subset hs]
    · exact Finset.sum_congr rfl fun I hi => by simp [a,hi]
    intro I _ hi
    simp [a,hi]
  rw [he]

theorem combined_short (hL : 2 ≤ Real.log (N:ℝ))
    (hc : 2 * Real.log (ceilingNorm K N:ℝ) ≤ Real.log (N:ℝ)^2)
    {a : IdlK → ℝ} (ha : Short N k a) : Short N (max 2 k + 1) (shortAlpha N + a) := by
  have hl : 1 ≤ Real.log (N:ℝ) := by linarith
  intro I hi
  rw [Pi.add_apply]
  refine (abs_add_le ..).trans ((add_le_add
    ((short_alpha_le hc I).trans (pow_le_pow_right₀ hl (le_max_left 2 k)))
    ((ha I hi).trans (pow_le_pow_right₀ hl (le_max_right 2 k)))).trans ?_)
  rw [← mul_two,pow_succ]
  exact mul_le_mul_of_nonneg_left hL (pow_nonneg (zero_le_one.trans hl) _)

theorem decompose (e : Coordinates K) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ a l t : IdlK → ℝ, Short N k a ∧ Tail N k l t ∧
      (𝔼 x ∈ centredBox e N, |remainder N x - expansion N a l t x|) ≤
        2 * Real.exp (-(level N (1/20))) := by
  obtain ⟨k,hk⟩ := short_cramer e
  refine ⟨max 2 k + 1,?_⟩
  filter_upwards [hk,small_lambda e,logN_tendsto.eventually (eventually_ge_atTop 2),
    log_ceiling (K:=K),ceiling_bound e] with N h hs hL hc hx
  obtain ⟨a,ha,he⟩ := h
  let U := splitAt K N
  let l := high U (lambda (K:=K))
  let t := divisorMean (high U (mu (K:=K)))
  refine ⟨shortAlpha N + a,l,t,combined_short hL hc ha,?_,?_⟩
  · intro I hi
    obtain ⟨h₁,h₂,h₃⟩ := tail_bound hc I hi
    exact ⟨h₁,h₂.trans (pow_le_pow_right₀ ((show (1:ℝ) ≤ 2 by norm_num).trans hL)
      (by omega)),h₃⟩
  have hp (x : 𝓞 K) (h : x ∈ centredBox e N) :
      |remainder N x - expansion N (shortAlpha N + a) l t x| ≤
        |tiny N x| + |primeModel K (cutoff N) x - firstSum N a x| := by
    have h₁ := exact_terms (hx x h)
    rw [remainder,expansion,first_add,h₁]
    convert abs_sub (tiny N x) (primeModel K (cutoff N) x - firstSum N a x) using 2
    unfold l t U
    ring
  rw [two_mul]
  refine (Finset.expect_le_expect hp).trans ?_
  rw [Finset.expect_add_distrib]
  exact add_le_add hs he

end SarnakK.PrimeClasses.Kai.Vaughan
