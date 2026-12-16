module

public import SarnakK.HeckeBridgeSample

/-!
# Simultaneous sampling of both marginals and their product

Only one density estimate is required, for the joint residue.
The selectors used for the three errors may be different.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {I I' V J Ω : Type} [Fintype I] [Fintype I'] [Fintype V] [Fintype Ω]
    [Fintype J] [Nonempty J] [DecidableEq I] [DecidableEq I']
    {Z : I → Type} {U : I' → Type}
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
    [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
    {q : ∀ i, V → Z i} {r : ∀ i, V → U i}
    {a : I → ℝ} {a' : I' → ℝ} {d e b ε R t C η : ℝ}

set_option maxHeartbeats 750000 in
theorem BandRate.transfer (h : BandRate (Fintype.card V) (Fintype.card J) b ε R t)
    (g : ShortBand q a d) (g' : ShortBand r a' e) (hd : d ≤ b) (he : e ≤ b)
    (f : J → V → ℂ) (hf : ∀ j v, ‖f j v‖ ≤ 1)
    (w : Ω → ℝ) (z : Ω → ∀ i, Z i) (y : Ω → ∀ i, U i)
    (hs : BlockSample w (fun x => (z x,y x)) C)
    (F : Ω → V → ℂ) (hη : 0 ≤ η) (hmesh : weightedMesh w f F η) :
    let L := C * ((ε + 2*η) * Fintype.card V)
    ‖∑ x, fluctuation (fun v => localMark q a (z x) v * localMark r a' (y x) v) (F x)‖ ≤ L ∧
    ‖∑ x, fluctuation (localMark q a (z x)) (F x)‖ ≤ L ∧
    ‖∑ x, fluctuation (localMark r a' (y x)) (F x)‖ ≤ L := by
  intro L
  refine ⟨?_,?_,?_⟩
  · refine sampled_max hs (fun p v => localMark q a p.1 v * localMark r a' p.2 v)
      (fun p v => mul_nonneg (g.mark_nonneg p.1 v) (g'.mark_nonneg p.2 v))
      ?_ f F hη hmesh ?_
    · intro v
      rw [product_expect]
      simp only [← Finset.mul_expect,g'.mark_mean,mul_one,g.mark_mean]
    · intro pick
      rw [product_expect]
      exact h.pair g g' hd he f hf (fun z y => pick (z,y))
  · refine sampled_max hs (fun p => localMark q a p.1)
      (fun p => g.mark_nonneg p.1) ?_ f F hη hmesh ?_
    · intro v
      rw [product_expect]
      simp only [Fintype.expect_const,g.mark_mean]
    · intro pick
      rw [product_expect,Finset.expect_comm]
      exact (Finset.expect_le_expect (fun y _ =>
        h.single g hd f hf (fun z => pick (z,y)))).trans_eq (Fintype.expect_const _)
  · refine sampled_max hs (fun p => localMark r a' p.2)
      (fun p => g'.mark_nonneg p.2) ?_ f F hη hmesh ?_
    · intro v
      rw [product_expect]
      simp only [Fintype.expect_const,g'.mark_mean]
    · intro pick
      rw [product_expect]
      exact (Finset.expect_le_expect (fun z _ =>
        h.single g' he f hf (fun y => pick (z,y)))).trans_eq (Fintype.expect_const _)

end SarnakK.RecordFit
