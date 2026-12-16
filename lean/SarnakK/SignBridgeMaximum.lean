module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Finite sums of maxima over nonclosed lists

Compactness is used only in the topology of pointwise convergence.
A bound on every finite selection from the original list extends to
its closure, so no measurable selection or countable list is required.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Set Topology

variable {ι X : Type} [TopologicalSpace X] {S : Set X}

theorem bounded_list_compact {T : Set (ι → ℂ)}
    (h : ∀ f ∈ T, ∀ i, ‖f i‖ ≤ 1) : IsCompact (closure T) := by
  let B : ι → Set ℂ := fun _ => Metric.closedBall 0 1
  have hc : IsCompact (Set.pi Set.univ B) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  intro f hf i _
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h f hf i)

theorem sum_max_of_selections (s : Finset ι) (f : ι → X → ℝ)
    (hs : S.Nonempty) (hc : IsCompact (closure S)) (hf : ∀ i, Continuous (f i))
    {B : ℝ} (h : ∀ φ : ι → X, (∀ i, φ i ∈ S) → (∑ i ∈ s, f i (φ i)) ≤ B) :
    (∑ i ∈ s, sSup (f i '' closure S)) ≤ B := by
  have hex (i : ι) := hc.exists_sSup_image_eq hs.closure (hf i).continuousOn
  choose φ hφ he using hex
  let C := {u : ι → X | (∑ i ∈ s, f i (u i)) ≤ B}
  have hclosed : IsClosed C :=
    isClosed_le (continuous_finsetSum (f := fun i (u : ι → X) => f i (u i))
      s (fun i _ => (hf i).comp (continuous_apply i))) continuous_const
  have sub : Set.pi Set.univ (fun _ : ι => S) ⊆ C :=
    fun u hu => h u (fun i => hu i (Set.mem_univ _))
  have hmem : φ ∈ closure (Set.pi Set.univ (fun _ : ι => S)) :=
    mem_closure_pi.mpr fun i _ => hφ i
  exact (Finset.sum_congr rfl (fun i _ => he i)).trans_le
    (show (∑ i ∈ s, f i (φ i)) ≤ B from closure_minimal sub hclosed hmem)

end SarnakK.OrdinaryLaw
