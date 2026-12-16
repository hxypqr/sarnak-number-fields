module

public import SarnakK.SignBridgeLiftRegion

/-!
# Converting the fourth layer back to a labelled network
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open Overlap RobustSet

variable {α V : Type} {G H : Finset (α × α)} (z : α → V) (S : Finset V)
    {L N : ℝ}

theorem subset_row (G : Finset (α × α)) (hL : 0 < L) (N : ℝ)
    (A : Finset ↥S) (x : ↥S) (hx : x ∈ A) :
    (1/L) * (∑ y ∈ A, labelKernel G z S L N x y) =
      (outgoing G z (A.image Subtype.val) x.val).card / N^2 := by
  let B := A.image Subtype.val
  let i : ↥B := ⟨x.val,Finset.mem_image_of_mem _ hx⟩
  have hs : ∑ y ∈ A, edgeCount G z x.val y.val = (outgoing G z B x.val).card := by
    rw [← Finset.sum_image (s := A) (f := (fun v => edgeCount G z x.val v))
      (g := Subtype.val) (fun a _ b _ he => Subtype.ext he)]
    rw [← Finset.sum_coe_sort B (edgeCount G z x.val)]
    exact edgeCount_row G z B i
  simp only [labelKernel,labelsOn,← Finset.mul_sum,← Nat.cast_sum]
  rw [hs,← mul_assoc,← mul_div_assoc,one_div,inv_mul_cancel₀ hL.ne']
  ring

theorem region_degree (G : Finset (α × α)) (hL : 0 < L) (hN : 0 < N)
    {σ t₀ t β : ℝ} {U W : Finset ↥S} {Z : ℕ → Finset ↥S}
    (h : LiftRegion (1/L) σ t₀ t β (onSet (labelKernel G z S L N) (Z 4)) U W Z)
    (x : V) (hx : x ∈ (Z 4).image Subtype.val) :
    t * N^2 ≤ ((outgoing G z ((Z 4).image Subtype.val) x).card:ℝ) := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  have hb := h.back 3 (by decide) a ha
  rw [onSet_degree _ ha (h.nested 3 4 (by decide))] at hb
  have hm := hb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (h.nested 3 4 (by decide)) (fun b _ _ => labelKernel_nonneg G z S hL N a b)) (by positivity))
  rw [subset_row z S G hL N _ _ ha,le_div_iff₀ (by positivity)] at hm
  exact hm

theorem region_nonempty {σ t₀ t β : ℝ} {U W : Finset ↥S} {Z : ℕ → Finset ↥S}
    {T : ↥S → ↥S → ℝ} (ht₀ : 0 < t₀) (h : LiftRegion (1/L) σ t₀ t β T U W Z) :
    ((Z 4).image Subtype.val).Nonempty := by
  have hU : U.Nonempty := by
    by_contra hempty
    have hsize := h.leftSize
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty,mass,Finset.card_empty,Nat.cast_zero,
      mul_zero] at hsize
    exact ht₀.not_ge hsize
  obtain ⟨x,hx⟩ := hU
  exact ⟨x.val,Finset.mem_image_of_mem _ (h.nested 0 4 (by decide)
    (by simp only [h.start,Finset.mem_union]; exact Or.inl hx))⟩

end SarnakK.SimLift
