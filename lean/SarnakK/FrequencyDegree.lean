module

public import SarnakK.EdgeComparison
public import SarnakK.LabelKernel

/-!
# Expansion bounds for the minimum degree of a labelled component

Test the operator estimate against the indicator of this component.
The main term pays for the true volume of the component, and the
error is unchanged upon restriction. No regularity is required.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open MeasureTheory SarnakK.RobustSet SarnakK.Overlap
open scoped BigOperators Classical

variable {V : Type}

theorem min_le_mean_bound [Fintype V] [Nonempty V] {m C ε t : ℝ} (hm : 0 < m)
    (T F : V → V → ℝ) (ht : ∀ x, t ≤ m * ∑ y, T x y)
    (hdom : ∀ x y, T x y ≤ C + F x y)
    (herr : ∀ f : V → ℝ, |m * ∑ x, f x * step m F f x| ≤ ε * (m * ∑ x, f x ^ 2)) :
    t ≤ ε + C * (m * Fintype.card V) := by
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have he := (le_abs_self _).trans (herr (fun _ => 1))
  simp only [step, one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at he
  have he' : (∑ x, m * ∑ y, F x y) ≤ ε * Fintype.card V := by
    apply le_of_mul_le_mul_left _ hm
    rw [mul_left_comm m ε]
    exact he
  have hsum (x : V) : t ≤ m * ((Fintype.card V : ℝ) * C) + m * ∑ y, F x y := by
    have h := (ht x).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun y _ => hdom x y)) hm.le)
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add] at h
  apply le_of_mul_le_mul_left _ hn
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hsum x)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at h
  linarith only [h,he']

variable {Ω J I : Type} [MeasurableSpace Ω] [Fintype I]
    {A S : Finset V} {μ : Measure Ω}
    {E : Finset ((↥A × J) × (↥A × J))} {Y N C W e t : ℝ}

theorem frequency_degree (hY : 0 < Y) (hN : 0 < N) (D : EdgeData μ I E Y N C W e)
    (hsub : S ⊆ A) (hne : S.Nonempty)
    (hmin : ∀ x ∈ S, t * N ^ 2 ≤ ((outgoing E (fun a => a.1.val) S x).card : ℝ)) :
    t ≤ (1 / Y) * (2 * e ^ 2) * W + C * ((1 / Y) * S.card) := by
  haveI : Nonempty ↥S := hne.to_subtype
  obtain ⟨F,hdom,herr⟩ := edge_comparison hY D
  obtain ⟨G,hg,hG⟩ := labelKernel_majorant E (fun a => a.1.val) S hsub hY hY N F hdom herr
  have hl (x : ↥S) : t ≤ (1 / Y) * ∑ y, labelKernel E (fun a => a.1.val) S Y N x y := by
    rw [labelKernel_row _ _ _ hY,le_div_iff₀ (sq_pos_of_pos hN)]
    exact hmin _ x.property
  have hh := min_le_mean_bound (by positivity) _ G hl hg hG
  rwa [Fintype.card_coe, div_self hY.ne', one_mul] at hh

end SarnakK.Frequency
