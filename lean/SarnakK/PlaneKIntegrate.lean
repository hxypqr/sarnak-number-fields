module

public import SarnakK.PlaneKChart

/-!
# Realizing a single logarithmic row from the common approximate gradient
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

open Flatten OrdinaryLaw

variable {e : Coordinates K} {z : 𝓞 K} {I : Set (𝓞 K)} {P : MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {l : ℤ} {Y H L B C : ℝ} {E d : ℕ}

def Corrected (e : Coordinates K) (z : 𝓞 K) (I : Set (𝓞 K))
    (P : MvPolynomial J ℝ) (l : ℤ) (Y : ℝ) (E : ℕ) (A : Jet J J) : Prop :=
  ∃ (m : ℕ) (Q : MvPolynomial J ℤ) (f : (J → ℝ) → ℝ), 0 < m ∧ m ≤ E ∧ Gradient A f ∧
    ∀ n ∈ I, 2 * Real.pi * ((l:ℝ) * MvPolynomial.eval (rawTime e n) P) =
      2 * Real.pi * ((MvPolynomial.eval (e n) Q:ℝ) / m) + f (scaledLog Y z n)

theorem Corrected.integrate {A : Jet J J} {W : J → ℝ}
    (h : Corrected e z I P l Y E A) (hbox : LogBox z I Y H L B)
    (hflat : Flat A d B C W) (hH : 0 < H) (hC : 0 ≤ C)
    (hE : (dK:ℝ)*C*(2*L) ≤ E) : ScalarRow e z I P l H E (Y • W) := by
  obtain ⟨m,Q,f,hm,hm',hf,he⟩ := h
  let a (n : 𝓞 K) := f (scaledLog Y z n) - ∑ j, W j * scaledLog Y z n j
  refine ⟨m,Q,a,hm,hm',?_,?_⟩
  · intro n hn y hy
    have ht := hflat.integrate hC hf (hbox.small n hn) (hbox.small y hy)
    rw [Fintype.card_fin] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_left (hbox.lip y hy n hn) (by positivity)).trans ?_)
    rw [← mul_assoc,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hE hH.le) (norm_nonneg _)
  intro n hn
  have ht : ∑ j, W j * scaledLog Y z n j = ∑ j, (Y • W) j * logCoord (atCentre z n) j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [scaledLog,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he n hn]
  unfold a
  rw [ht]
  ring

end SarnakK.PrimeTransfer.ArchPeriod
