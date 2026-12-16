module

public import SarnakK.RaisingBridgeOverlap

/-!
# Passing from smooth prime weights to the overlap graph

The graph itself only involves the original words. The cost of
deleting the old arithmetic mark is a sum of errors indexed by two
prime labels and two centres.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical ComplexConjugate

variable {I J X L : Type} [Fintype I] [Fintype J] [Fintype X]
    {v : I × J → X → ℂ} {p : I × J → L} {P : Finset L}
    {w : I × J → ℂ} {τ M : ℝ}

theorem graph_shrink (hw : ∀ a, ‖w a‖ ≤ 1) :
    graph (fun a x => w a * v a x) p τ ⊆ graph v p τ := by
  intro e h
  obtain ⟨ha,hn,hτ⟩ := graph_spec.mp h
  obtain ⟨x,hx,hy⟩ := (Finset.mem_filter.mp ha).2
  refine graph_spec.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,x,right_ne_zero_of_mul hx,right_ne_zero_of_mul hy⟩,hn,hτ.trans ?_⟩
  rw [plain_phase,norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (hw _))

theorem error_shrink (hw : ∀ a, ‖w a‖ ≤ 1) (ν : X → ℝ) :
    (∑ e ∈ active (fun a x => w a * v a x),
      ‖weighted (fun a x => w a * v a x) ν e - plain (fun a x => w a * v a x) e‖) ≤
      ∑ a, ∑ b, ‖weighted v ν (a,b) - plain v (a,b)‖ := by
  rw [← Fintype.sum_prod_type (fun e : (I × J) × (I × J) =>
    ‖weighted v ν e - plain v e‖)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (active (fun a x => w a * v a x)))
    (fun _ _ _ => norm_nonneg _))
  refine Finset.sum_le_sum fun e _ => ?_
  rw [weighted_phase,plain_phase,← mul_sub,norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (hw _))

theorem smooth_energy (hw : ∀ a, ‖w a‖ ≤ 1)
    (ht : UniqueTargets (fun a x => w a * v a x) p) (hp : ∀ a, p a ∈ P)
    (ν : X → ℝ) (u : X → ℂ) (hν : ∀ x, 0 ≤ ν x) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hbound : ∀ e,
      ‖plain (fun a x => w a * v a x) e‖ ≤ M) :
    (∑ i, ‖∑ x, (ν x : ℂ) * u x * (∑ q, w (i,q) * v (i,q) x)‖) ^ 2 ≤
      (∑ x, ν x) * ((∑ a, ∑ b, ‖weighted v ν (a,b) - plain v (a,b)‖) +
        (Fintype.card (I × J) : ℝ) * M +
        ((Fintype.card (I × J) : ℝ) * P.card) * τ + (graph v p τ).card * M) := by
  have hf : ∀ q ∈ P, (P.filter fun r => id r = id q).card ≤ 1 := by
    intro q _
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  have h := opened_energy ht hp id hf ν u hν hu hτ hM (fun e _ => hbound e)
  simp only [Function.id_comp,Nat.cast_one,mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun x _ => hν x))
  exact add_le_add (add_le_add (add_le_add (error_shrink hw ν) le_rfl) le_rfl)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (graph_shrink hw))) hM)

end SarnakK.Overlap
