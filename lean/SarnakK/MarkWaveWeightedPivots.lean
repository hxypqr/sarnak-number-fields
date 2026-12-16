module

public import SarnakK.MarkWaveMatrixInverse

/-!
# Choosing pivot rows in order of increasing weight

Extend an independent set one layer at a time. Every row is then
spanned by pivot rows of no larger weight.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open Submodule Matrix
open scoped Classical BigOperators

variable {I J V : Type} [AddCommGroup V] [Module ℝ V]

theorem partial_pivots (v : I → V) (w : I → ℕ) (n : ℕ) :
    ∃ t : Set I, t ⊆ {i | w i < n} ∧ LinearIndepOn ℝ v t ∧
      ∀ i, w i < n → v i ∈ span ℝ (v '' {j | j ∈ t ∧ w j ≤ w i}) := by
  induction n with
  | zero => exact ⟨∅,Set.empty_subset _,linearIndepOn_empty _ _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨t,ht,hv,hp⟩ := ih
    have hc : t ⊆ {i | w i < n+1} := fun i hi => Nat.lt_succ_of_lt (ht hi)
    refine ⟨hv.extend hc,hv.extend_subset hc,hv.linearIndepOn_extend hc,fun i hi => ?_⟩
    by_cases h : w i < n
    · refine span_mono (Set.image_mono ?_) (hp i h)
      exact fun j hj => ⟨hv.subset_extend hc hj.1,hj.2⟩
    have hh := hv.image_subset_span_image_extend hc (show v i ∈ v '' {a | w a < n+1} from
      ⟨i,hi,rfl⟩)
    refine span_mono (Set.image_mono ?_) hh
    intro j hj
    have hu : w j < n+1 := hv.extend_subset hc hj
    exact ⟨hj,by omega⟩

theorem weighted_pivots [Fintype I] (v : I → V) (w : I → ℕ) :
    ∃ t : Finset I, LinearIndepOn ℝ v (t : Set I) ∧
      ∀ i, v i ∈ span ℝ (v '' {j | j ∈ t ∧ w j ≤ w i}) := by
  obtain ⟨t,_,ht,hv⟩ := partial_pivots v w (Finset.univ.sup w+1)
  refine ⟨t.toFinset,by rwa [Set.coe_toFinset],fun i => ?_⟩
  simp only [Set.mem_toFinset]
  exact hv i (Nat.lt_succ_of_le (Finset.le_sup (f := w) (Finset.mem_univ _)))

theorem equal_on_span [Fintype J] {v : I → J → ℝ} {t : Set I} {x y z : J → ℝ}
    (h : ∀ i ∈ t, dotProduct (v i) x = dotProduct (v i) y) (hz : z ∈ span ℝ (v '' t)) :
    dotProduct z x = dotProduct z y := by
  induction hz using Submodule.span_induction with
  | mem _ ha => obtain ⟨i,hi,rfl⟩ := ha; exact h i hi
  | zero => simp
  | add a b _ _ ha hb => rw [add_dotProduct,add_dotProduct,ha,hb]
  | smul a b _ hb => rw [smul_dotProduct,smul_dotProduct,hb]

end SarnakK.PrimeTransfer.MarkWave
