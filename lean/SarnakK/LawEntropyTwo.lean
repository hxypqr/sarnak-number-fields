module

public import SarnakK.LawEntropySuffix
public import SarnakK.LawEntropySlice

/-!
# The two sampled dictionaries for the row comparisons

The first selector is indexed only by the prefix. The terminal selector
can also use the suffix. Both estimates are obtained from one seed bound.
After the row comparisons a single suffix can be fixed while keeping
the estimate averaged over all prefixes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A B : EntropyHistory e R U}

theorem EntropySuffix.select (D : EntropySuffix A B) (cost : A.Index → D.Index → ℝ)
    {b : ℝ} (h : ∑ i, A.prob i * (∑ j, D.prob j * cost i j) ≤ b) :
    ∃ j, ∑ i, A.prob i * cost i j ≤ b := by
  have hn : (Finset.univ : Finset D.Index).Nonempty := by
    by_contra h₀
    have hm := D.mass
    rw [Finset.not_nonempty_iff_eq_empty.mp h₀,Finset.sum_empty] at hm
    exact zero_ne_one hm
  let f j := ∑ i, A.prob i * cost i j
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image _ f hn
  refine ⟨j,le_trans ?_ h⟩
  calc
    _ = ∑ t, D.prob t * f j := by rw [← Finset.sum_mul,D.mass,one_mul]
    _ ≤ ∑ t, D.prob t * f t :=
      Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hj t ht) (D.nonneg t)
    _ = _ := by
      simp only [f,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {n : ℕ} (S : EntropySchedule e R U n)

set_option maxHeartbeats 1600000 in
theorem EntropySchedule.two (hR : Tendsto R (U : Filter ℕ) atTop)
    {A₀ : EntropyState e R U} (h0 : S.history 0 = EntropyHistory.start A₀)
    {E : ℝ} (h : ∃ g : EntropyWord A₀, g.error ≤ E) (m : ℕ) (hm : m ≤ n)
    (D : EntropySuffix (S.history m) (S.history n))
    {η ξ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (lo : ∀ i, EntropySlice ((S.history m).state i) η)
    (up : ∀ x, EntropySlice ((S.history n).state x) ξ) :
    ∃ a : ∀ i, EntropyWord (lo i).state,
    ∃ w : ∀ i j, EntropyWord (up (D.join (i,j))).state,
      (∑ i, (S.history m).prob i * (a i).error ≤ η * (S.bound (Real.sqrt E) m)^2) ∧
      ∑ i, (S.history m).prob i * (∑ j, D.prob j * (w i j).error) ≤
        ξ * (S.bound (Real.sqrt E) n)^2 := by
  obtain ⟨a,ha⟩ := (S.from_seed hR h0 h m hm).on_slices hR hη lo
  obtain ⟨w,hw⟩ := (S.from_seed hR h0 h n le_rfl).on_slices hR hξ up
  exact ⟨a,fun i j => w (D.join (i,j)),ha,(D.average (fun x => (w x).error)).le.trans hw⟩

end SarnakK.OrdinaryLaw
