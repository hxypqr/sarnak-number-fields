module

public import SarnakK.MixedKKaiDecompose

/-!
# Testing the three Vaughan terms against a bounded complex sequence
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

def pairing (e : Coordinates K) (N : ℕ) (f : 𝓞 K → ℝ) (W : 𝓞 K → ℂ) :=
  𝔼 x ∈ centredBox e N, (f x:ℂ) * W x

variable {e : Coordinates K} {W : 𝓞 K → ℂ}

theorem pairing_add (f g : 𝓞 K → ℝ) :
    pairing e N (fun x => f x + g x) W = pairing e N f W + pairing e N g W := by
  simp only [pairing,Complex.ofReal_add,add_mul,Finset.expect_add_distrib]

theorem pairing_sub (f g : 𝓞 K → ℝ) :
    pairing e N (fun x => f x - g x) W = pairing e N f W - pairing e N g W := by
  simp only [pairing,Complex.ofReal_sub,sub_mul,Finset.expect_sub_distrib]

theorem pairing_bound (hW : ∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) (f : 𝓞 K → ℝ) :
    ‖pairing e N f W‖ ≤ 𝔼 x ∈ centredBox e N, |f x| := by
  rw [pairing,Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,norm_div,
    Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ((norm_sum_le ..).trans
    (Finset.sum_le_sum fun x hx => ?_)) (by positivity)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hW x hx)

theorem pairing_terms (a l t : IdlK → ℝ) :
    pairing e N (expansion N a l t) W =
      pairing e N (logPart N) W - pairing e N (firstSum N a) W +
      pairing e N (secondSum N l t) W := by
  unfold expansion
  rw [pairing_add,pairing_sub]

theorem test_decompose (e : Coordinates K) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ a l t : IdlK → ℝ, Short N k a ∧ Tail N k l t ∧
      ∀ W : 𝓞 K → ℂ, (∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) →
      ‖pairing e N (remainder N) W‖ ≤ 2 * Real.exp (-(level N (1/20))) +
        ((‖pairing e N (logPart N) W‖ + ‖pairing e N (firstSum N a) W‖) +
          ‖pairing e N (secondSum N l t) W‖) := by
  obtain ⟨k,hk⟩ := decompose e
  refine ⟨k,?_⟩
  filter_upwards [hk] with N h
  obtain ⟨a,l,t,ha,ht,he⟩ := h
  refine ⟨a,l,t,ha,ht,fun W hW => ?_⟩
  have h₀ := (pairing_bound hW (fun x => remainder N x - expansion N a l t x)).trans he
  rw [pairing_sub] at h₀
  refine (norm_le_norm_sub_add _ (pairing e N (expansion N a l t) W)).trans
    (add_le_add h₀ ?_)
  rw [pairing_terms]
  exact (norm_add_le ..).trans (add_le_add_left (norm_sub_le ..) _)

end SarnakK.PrimeClasses.Kai.Vaughan
