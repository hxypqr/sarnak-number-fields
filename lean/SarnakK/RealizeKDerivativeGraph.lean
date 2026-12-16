module

public import SarnakK.RealizeKDerivativeCS

/-!
# Exact additive constraints on frequencies of first derivatives

A weighted character in the base point gives a vanishing average on
each parallelogram whose four frequencies fail the additive relation.
This bounds a fourth power of a correlation by the normalized additive
energy of the partial graph of frequencies.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
  {f β : G → ℂ} {H : Set G} (ψ : G → AddChar G ℂ)

def character (β : G → ℂ) (h x : G) : ℂ := β h * ψ h x

def slope (d h : G) : AddChar G ℂ := ψ (h+d) - ψ h

def compatible (H : Set G) (d k h : G) : Prop :=
  h ∈ H ∧ h+d ∈ H ∧ h+k ∈ H ∧ h+k+d ∈ H ∧
    ψ (h+k+d) + ψ h = ψ (h+k) + ψ (h+d)

def graphEnergy (H : Set G) : ℝ :=
  𝔼 d, 𝔼 k, 𝔼 h, if compatible ψ H d k h then (1:ℝ) else 0

theorem difference_character (β : G → ℂ) (d h x : G) :
    difference (character ψ β) d h x = (β (h+d) * conj (β h)) * slope ψ d h x := by
  rw [difference,character,character,map_mul,slope,AddChar.sub_apply,AddChar.map_neg_eq_conj]
  ring

theorem parallelogram_character (β : G → ℂ) (d k h x : G) :
    parallelogram (character ψ β) d k h x =
      parallelogram (character ψ β) d k h 0 * (slope ψ d (h+k) - slope ψ d h) x := by
  simp only [parallelogram,difference_character,zero_add,AddChar.map_zero_eq_one,map_one,
    AddChar.map_add_eq_mul,map_mul,AddChar.sub_apply,AddChar.map_neg_eq_conj]
  ring

theorem parallelogram_norm (hβ : ∀ h, ‖β h‖ ≤ 1) (d k h x : G) :
    ‖parallelogram (character ψ β) d k h x‖ ≤ 1 := by
  have hd (a y : G) : ‖difference (character ψ β) d a y‖ ≤ 1 := by
    rw [difference_character,norm_mul,norm_mul,Complex.norm_conj,AddChar.norm_apply,mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hβ _)).trans (hβ _)
  rw [parallelogram,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hd _ _)).trans (hd _ _)

theorem parallelogram_zero (hH : ∀ h, h ∉ H → β h = 0) (d k h : G)
    (hc : ¬ compatible ψ H d k h) :
    (𝔼 x, parallelogram (character ψ β) d k h x) = 0 := by
  by_cases hn : slope ψ d (h+k) - slope ψ d h = 0
  · have he : ψ (h+k+d) + ψ h = ψ (h+k) + ψ (h+d) := by
      rw [sub_eq_zero,slope,slope,sub_eq_sub_iff_add_eq_add] at hn
      exact hn.trans (add_comm _ _)
    by_cases h₀ : h ∈ H
    · by_cases h₁ : h+d ∈ H
      · by_cases h₂ : h+k ∈ H
        · have h₃ : h+k+d ∉ H := fun a => hc ⟨h₀,h₁,h₂,a,he⟩
          simp [parallelogram,difference_character,hH _ h₃]
        simp [parallelogram,difference_character,hH _ h₂]
      simp [parallelogram,difference_character,hH _ h₁]
    simp [parallelogram,difference_character,hH _ h₀]
  rw [Finset.expect_congr rfl (fun x _ => parallelogram_character ψ β d k h x),
    ← Finset.mul_expect,Fintype.expect_eq_sum_div_card,
    AddChar.sum_eq_zero_iff_ne_zero.mpr hn,zero_div,mul_zero]

theorem graph_energy_bound (hf : ∀ x, ‖f x‖ ≤ 1) (hβ : ∀ h, ‖β h‖ ≤ 1)
    (hH : ∀ h, h ∉ H → β h = 0) :
    ‖𝔼 h, 𝔼 x, multiplicativeDiff f h x * character ψ β h x‖^4 ≤ graphEnergy ψ H := by
  refine (correlation_bound hf _).trans (Finset.expect_le_expect fun d _ =>
    Finset.expect_le_expect fun k _ => (avg_norm _).trans (Finset.expect_le_expect fun h _ => ?_))
  split
  · exact (avg_norm _).trans (Finset.expect_le Finset.univ_nonempty fun x _ =>
      parallelogram_norm ψ hβ _ _ _ _)
  next hc =>
    rw [parallelogram_zero ψ hH d k h hc,norm_zero]

end SarnakK.Hecke.CoordinateInverse.Derivative
