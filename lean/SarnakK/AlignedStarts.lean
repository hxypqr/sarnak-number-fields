module

public import SarnakK.Dynamics

/-!
# Recovering the ordinary average from aligned starts

The translates of a fixed residue by a transversal of an ideal quotient
partition the whole ring. On a regular window, each translate incurs a
boundary error tending to zero even when the observable varies with the
window. This is the alignment step before removing a divisibility mark.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology
open scoped BigOperators Classical

private theorem shift_error {G : Type} [AddCommGroup G]
    {A : ℝ → Finset G} {W : ℝ → ℝ} (reg : RegularWindows A W) (i : G)
    (u : ℝ → G → ℝ) {B : ℝ} (hB : 0 < B) (hu : ∀ T n, |u T n| ≤ B) :
    Tendsto (fun T => ((∑ n ∈ A T, u T (n + i)) - ∑ n ∈ A T, u T n) / W T)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : 0 < ε / (2 * B) := by positivity
  filter_upwards [reg.pos, reg.shift i _ hd] with T hW hs
  have h := hs (fun n => u T n / B) (fun n => by
    rw [abs_div, abs_of_pos hB, div_le_one hB]
    exact hu T n)
  rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, abs_div, abs_of_pos hB,
    div_le_iff₀ hB] at h
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hW, div_lt_iff₀ hW]
  refine h.trans_lt ?_
  calc
    ε / (2 * B) * W T * B = ε * W T / 2 := by field_simp
    _ < ε * W T := half_lt_self (by positivity)

/-- Translate from one fixed public residue to all residue classes.
The scaling is the index of the ideal, independently of the window.
No periodicity or independence hypothesis is imposed on the observable. -/
theorem aligned_starts {R V : Type} [CommRing R] [Fintype V]
    {A : ℝ → Finset R} {W : ℝ → ℝ} (reg : RegularWindows A W)
    (q : Ideal R) [Fintype (R ⧸ q)] (a : R ⧸ q) (v : V → R) (e : V ≃ (R ⧸ q))
    (hv : ∀ i, Ideal.Quotient.mk q (v i) = e i)
    (F : ℝ → R → ℝ) {B : ℝ} (hB : 0 < B) (hF : ∀ T n, |F T n| ≤ B) :
    Tendsto (fun T => (Fintype.card (R ⧸ q) : ℝ) *
      (𝔼 i, ∑ n ∈ A T, if Ideal.Quotient.mk q n = a then F T (n + v i) else 0) / W T -
      (∑ n ∈ A T, F T n) / W T) atTop (𝓝 0) := by
  let f (i : V) (T : ℝ) (n : R) :=
    if Ideal.Quotient.mk q n = a + e i then F T n else 0
  have hf (i : V) (T : ℝ) (n : R) : |f i T n| ≤ B := by
    unfold f
    split
    · exact hF T n
    · simpa using hB.le
  have hs (i : V) (T : ℝ) (n : R) : f i T (n + v i) =
      if Ideal.Quotient.mk q n = a then F T (n + v i) else 0 := by
    simp only [f, map_add, hv, add_left_inj]
  have hsum (T : ℝ) (n : R) : (∑ i, f i T n) = F T n := by
    rw [Fintype.sum_eq_single (e.symm (Ideal.Quotient.mk q n - a))]
    · have ha : a + e (e.symm (Ideal.Quotient.mk q n - a)) = Ideal.Quotient.mk q n := by
        rw [Equiv.apply_symm_apply]
        abel
      exact ite_eq_left ha.symm
    · intro i hi
      have hn : Ideal.Quotient.mk q n ≠ a + e i := by
        intro h
        apply hi
        apply e.injective
        rw [Equiv.apply_symm_apply, h]
        abel
      exact ite_eq_right hn
  have ht := tendsto_finsetSum (Finset.univ : Finset V) (fun i _ =>
    shift_error reg (v i) (f i) hB (hf i))
  simp only [Finset.sum_const_zero] at ht
  refine ht.congr' (Eventually.of_forall fun T => ?_)
  dsimp only
  have he : (∑ i, ∑ n ∈ A T, f i T n) = ∑ n ∈ A T, F T n := by
    rw [Finset.sum_comm]
    simp only [hsum]
  have hq : (Fintype.card (R ⧸ q) : ℝ) ≠ 0 := by positivity
  rw [← Finset.sum_div, Finset.sum_sub_distrib, he, sub_div,
    Fintype.expect_eq_sum_div_card, Fintype.card_congr e, mul_div_cancel₀ _ hq]
  simp only [hs]

end SarnakK
