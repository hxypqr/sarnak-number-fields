module

public import SarnakK.SignBridgeLiftDelete

/-!
# Uniform layer and path estimates for every sufficiently close subgraph
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open Overlap RobustSet

variable {α V : Type} {G H : Finset (α × α)} (z : α → V) (S : Finset V)
    {L N : ℝ}

set_option maxHeartbeats 850000 in
theorem retained_region {t₀ t C ε b e σ β : ℝ} (h : H ⊆ G) (hL : 0 < L) (hN : 0 < N)
    (ht : 0 < t) (ht₀ : t ≤ t₀) (hc : 0 < C) (he : 0 ≤ e)
    (hε : 8 * ε ≤ t) (hb : 8 * C * b ≤ t)
    (hgap : 4 * e + t * (1/L) ≤ t * b)
    (hsize : 4 * e ≤ t * (t₀/2)) (hsmall : 16 * (e + 2*(4*e/t)) ≤ β)
    (hs : ∀ a b, (a,b) ∈ G → (b,a) ∈ G)
    (hr : ∀ x, (1/L * ∑ y, labelKernel G z S L N x y) ≤ 1)
    (hl : ((G \ H).card:ℝ) ≤ e * L * N^2)
    (E : ↥S → ↥S → ℝ) (hdom : ∀ x y, labelKernel G z S L N x y ≤ C + E x y)
    (hE : ∀ f : ↥S → ℝ, |1/L * ∑ x, f x * step (1/L) E f x| ≤ ε * (1/L * ∑ x, f x ^ 2))
    {U W : Finset ↥S} {Z : ℕ → Finset ↥S}
    (hreg : LiftRegion (1/L) σ t₀ t (3/4 * β) (onSet (labelKernel G z S L N) (Z 4)) U W Z) :
    let R := removed z S G H L N t (Z 4)
    t * mass (1/L) R ≤ 4*e ∧
      LiftRegion (1/L) σ (t₀/2) (t/2) (β/2)
        (onSet (labelKernel H z S L N) (Z 4 \ R)) (U \ R) (W \ R) (fun i => Z i \ R) := by
  intro R
  have hm : 0 ≤ 1/L := by positivity
  have hdel := kernel_loss z S h hL hN (Z 4) hl
  have hp := onSet_nonneg _ (labelKernel_nonneg H z S hL N) (Z 4)
  have hd := restricted_mono z S h hL N (Z 4)
  have hmaj (x y) := (onSet_le _ (labelKernel_nonneg G z S hL N) (Z 4) x y).trans (hdom x y)
  have hε' : 8*C*(ε/C) ≤ t := by
    have hh : C*(ε/C) = ε := by field_simp
    rwa [mul_assoc,hh]
  have hE' : ∀ f : ↥S → ℝ, |1/L * ∑ x, f x * step (1/L) E f x| ≤
      C * (ε/C) * (1/L * ∑ x, f x ^ 2) := by
    rw [show C*(ε/C) = ε by field_simp]
    exact hE
  have hm' : t * mass (1/L) R ≤ 4*e :=
    forced_budget hm ht hc.le he hε' hb hgap _ _ E hp hd hdel hmaj hE' (Z 4)
  refine ⟨hm',?_⟩
  rw [← retained_kernel]
  convert surviving_region hm ht ht₀ _ _
    (onSet_symmetric _ (labelKernel_symm G z S hs L N) (Z 4))
    (onSet_rows hm _ (labelKernel_nonneg G z S hL N) hr (Z 4))
    hp hd hdel hreg R (forced_half_rows hm t _ _ hp (Z 4)) hm' hsize hsmall using 1 <;>
      first | (congr 2; exact Subsingleton.elim _ _) | (funext j; congr 2; exact Subsingleton.elim _ _)

end SarnakK.SimLift
