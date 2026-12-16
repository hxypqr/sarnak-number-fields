module

public import SarnakK.SeedMultiplicity

/-!
# Density of a translated multiplication image

This is a finite Haar identity. Multiplication need not be injective
and the kernel size is not an input. The mean of the image indicator
determines the normalizing factor.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset
open scoped Classical BigOperators

variable {X : Type} [CommRing X] [Fintype X]

theorem finite_push (a u : X) (n : ℝ) (f : X → ℝ)
    (hn : (𝔼 z : X, if a ∣ z then n else 0) = 1) :
    (𝔼 x, f (a*x + u)) = 𝔼 z, (if a ∣ z-u then n else 0) * f z := by
  let g (z : X) := (if a ∣ z-u then n else 0) * f z
  have h₁ (x : X) : (𝔼 z, g (z + (a*x + u))) = 𝔼 y, g y :=
    Fintype.expect_equiv (Equiv.addRight (a*x+u)) _ _ fun _ => rfl
  have h₂ (z : X) : (𝔼 x, g (z + (a*x + u))) =
      (if a ∣ z then n else 0) * 𝔼 x, f (a*x + u) := by
    rw [mul_expect]
    by_cases hz : a ∣ z
    · obtain ⟨b,rfl⟩ := hz
      refine Fintype.expect_equiv (Equiv.addLeft b) _ _ fun x => ?_
      change g (a*b + (a*x + u)) = (if a ∣ a*b then n else 0) * f (a*(b+x)+u)
      unfold g
      rw [← add_assoc,add_sub_cancel_right,← mul_add,ite_eq_left (dvd_mul_right _ _),
        ite_eq_left (dvd_mul_right _ _)]
    · refine expect_congr rfl fun x _ => ?_
      have hnd : ¬a ∣ z + a*x := fun h => hz ((dvd_add_left (dvd_mul_right a x)).mp h)
      simp [g,← add_assoc,hnd,hz]
  have h := expect_comm univ univ (fun (x z : X) => g (z + (a*x + u)))
  simp only [h₁,h₂,Fintype.expect_const,← expect_mul,hn,one_mul] at h
  exact h.symm

theorem normalized_push (a u : X) {n : ℝ} (hp : 0 < n) (f : X → ℝ)
    (hn : (𝔼 z : X, if a ∣ z then n else 0) = 1) :
    n⁻¹ * (𝔼 x, f (a*x + u)) = 𝔼 z, if a ∣ z-u then f z else 0 := by
  rw [finite_push a u n f hn,mul_expect]
  refine expect_congr rfl fun z _ => ?_
  split <;> simp [hp.ne']

variable {β : Type}

theorem dominated_multipliers (B : Finset β) (a u b : β → X) (n : β → ℝ)
    (hp : ∀ d ∈ B, 0 < n d)
    (hn : ∀ d ∈ B, (𝔼 z : X, if a d ∣ z then n d else 0) = 1)
    (ha : ∀ d ∈ B, b d ∣ a d) (hu : ∀ d ∈ B, b d ∣ u d)
    {μ : ℝ} (hμ : 0 < μ) :
    DominatedImage B (fun d => μ⁻¹ * (n d)⁻¹) (fun d x => a d*x + u d)
      (fun z => ∑ d ∈ B, if b d ∣ z then 1 else 0) μ := by
  intro f hf
  simp only [mul_assoc,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hμ.le)
  simp only [sum_mul,expect_sum_comm]
  refine sum_le_sum fun d hd => ?_
  rw [normalized_push (a d) (u d) (hp d hd) f (hn d hd)]
  refine expect_le_expect fun z _ => ?_
  by_cases hz : a d ∣ z - u d
  · have hb : b d ∣ z := (dvd_sub_left (hu d hd)).mp ((ha d hd).trans hz)
    simp [hz,hb]
  · by_cases hb : b d ∣ z <;> simp [hb,hz,hf]

end SarnakK.Seed
