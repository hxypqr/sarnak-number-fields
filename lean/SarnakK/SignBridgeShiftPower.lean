module

public import SarnakK.SignBridgeMixedLaw
public import SarnakK.RowSignInner
public import SarnakK.RowSignZero

/-!
# Translating a slice into a larger box can only decrease the normalized power
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]

variable {A G : Type} [AddCommGroup A] [AddCommGroup G]
    {B M : Finset A} {ρ : A →+ G} {z : A}

theorem shifted_preserves (h : PreservesDiff M ρ) (hs : ∀ x ∈ B, z+x ∈ M) :
    PreservesDiff B ρ := by
  intro x hx y hy t ht u hu he
  simpa only [add_sub_add_left_eq_sub] using
    h _ (hs _ hx) _ (hs _ hy) _ (hs _ ht) _ (hs _ hu) (by simpa using he)

theorem shifted_zero (h : PreservesDiff M ρ) (hs : ∀ x ∈ B, z+x ∈ M)
    (f : A → ℂ) (hf : ∀ x, x ∉ B → f x = 0) (t : G) :
    extendZero M ρ (fun y => f (y-z)) (t+ρ z) = extendZero B ρ f t := by
  by_cases hb : ∃ x ∈ B, ρ x = t
  · obtain ⟨x,hx,rfl⟩ := hb
    rw [add_comm (ρ x),← map_add,extendZero_apply h _ (hs _ hx),
      extendZero_apply (shifted_preserves h hs) f hx,add_sub_cancel_left]
  · conv_rhs => rw [extendZero,dite_eq_right hb]
    by_cases hm : ∃ y ∈ M, ρ y = t+ρ z
    · obtain ⟨y,hy,he⟩ := hm
      rw [← he,extendZero_apply h _ hy]
      exact hf _ fun hu => hb ⟨y-z,hu,by rw [map_sub,he,add_sub_cancel_right]⟩
    · exact dite_eq_right hm

variable [Fintype G]

theorem shifted_sum (h : PreservesDiff M ρ) (hs : ∀ x ∈ B, z+x ∈ M)
    (n : ℕ) (f : A → ℂ) (hf : ∀ x, x ∉ B → f x = 0) :
    complexCubeSum M (n+1) (fun y => f (y-z)) = complexCubeSum B (n+1) f := by
  have hu := mixed_shift (List.replicate (n+1) (uniform G))
    (extendZero M ρ (fun y => f (y-z))) (ρ z)
  simp only [shifted_zero h hs f hf,mixed_uniform,
    complexPower_extendZero (shifted_preserves h hs),complexPower_extendZero h] at hu
  exact (div_left_inj' (by positivity : (Fintype.card G : ℝ)^(n+2) ≠ 0)).mp hu.symm

theorem shifted_power (h : PreservesDiff M ρ) (hs : ∀ x ∈ B, z+x ∈ M)
    (n : ℕ) (f : A → ℂ) (hf : ∀ x, x ∉ B → f x = 0) :
    complexBoxUniformity M (n+1) (fun y => f (y-z)) ^ (2^(n+1) : ℕ) ≤
      complexBoxUniformity B (n+1) f ^ (2^(n+1) : ℕ) := by
  have hB := shifted_preserves h hs
  rw [complexBoxUniformity_pow h,complexBoxUniformity_pow hB,shifted_sum h hs n f hf]
  by_cases hb : cubesIn B (n+1) = ∅
  · simp [complexCubeSum,hb]
  have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hb)
  exact div_le_div_of_nonneg_left (complexCubeSum_nonneg hB n f)
    (by positivity) (Nat.cast_le.mpr (cubesIn_translate_lower _ _ hs))

end SarnakK.PrimeTransfer.MarkWave.Short
