module

public import Mathlib

/-!
# Nets in a compact subset of a finite-dimensional normed space

A separated set has disjoint closed half-radius balls. Haar scaling
bounds its cardinality, including in dimension zero. Adding an uncovered
point grows a separated set, so a bounded number of steps suffices.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open MeasureTheory Metric

private theorem net_of_packing {E : Type} [MetricSpace E] {S : Set E}
    {ε C : ℝ} (hε : 0 < ε)
    (hp : ∀ t : Finset E, (↑t : Set E) ⊆ S →
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ε < dist x y) → (t.card : ℝ) ≤ C) :
    ∃ t : Finset E, (↑t : Set E) ⊆ S ∧ (t.card : ℝ) ≤ C ∧
      ∀ x ∈ S, ∃ y ∈ t, dist x y ≤ ε := by
  classical
  by_contra hn
  have grow (n : ℕ) : ∃ t : Finset E, (↑t : Set E) ⊆ S ∧ t.card = n ∧
      ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ε < dist x y := by
    induction n with
    | zero => exact ⟨∅, by simp, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht, hc, hs⟩ := ih
      have bad : ¬ (∀ x ∈ S, ∃ y ∈ t, dist x y ≤ ε) :=
        fun h => hn ⟨t, ht, hp t ht hs, h⟩
      push Not at bad
      obtain ⟨x, hx, hx'⟩ := bad
      have hxt : x ∉ t := by
        intro hm
        have h := hx' x hm
        rw [dist_self] at h
        exact hε.not_ge h.le
      refine ⟨insert x t, ?_, by rw [Finset.card_insert_of_notMem hxt, hc], ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset hx ht
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with hax | ha
        · subst a
          exact hx' b ((Finset.mem_insert.mp hb).resolve_left hab.symm)
        rcases Finset.mem_insert.mp hb with hbx | hb
        · subst b
          rw [dist_comm]
          exact hx' a ha
        exact hs a ha b hb hab
  obtain ⟨n, hn'⟩ := exists_nat_gt C
  obtain ⟨t, ht, hc, hs⟩ := grow n
  exact hn'.not_ge (by rw [← hc]; exact hp t ht hs)

theorem compact_net {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ t : Finset E, (↑t : Set E) ⊆ S ∧
        (t.card : ℝ) ≤ C * (ε⁻¹) ^ Module.finrank ℝ E ∧
        ∀ x ∈ S, ∃ y ∈ t, dist x y ≤ ε := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  haveI : Measure.IsAddHaarMeasure μ := by unfold μ; infer_instance
  obtain ⟨R, hR, hb⟩ := hS.isBounded.exists_pos_norm_le
  let D := Module.finrank ℝ E
  refine ⟨(2 * (R + 1)) ^ D, by positivity, ?_⟩
  intro ε hε hε'
  refine net_of_packing hε ?_
  intro t ht hsep
  let B (x : E) := closedBall x (ε / 2)
  have hsub : (⋃ x ∈ t, B x) ⊆ closedBall (0 : E) (R + 1) := by
    refine Set.iUnion₂_subset fun x hx z hz => mem_closedBall.mpr ?_
    have h : dist z x ≤ ε / 2 := mem_closedBall.mp hz
    refine (dist_triangle z x 0).trans ?_
    rw [dist_zero_right]
    linarith [hb x (ht hx)]
  have hd : Set.PairwiseDisjoint (↑t) B := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    have h := (hsep x hx y hy hxy).trans_le (dist_triangle x z y)
    rw [dist_comm x] at h
    linarith [show dist z x ≤ ε / 2 from mem_closedBall.mp hz,
      show dist z y ≤ ε / 2 from mem_closedBall.mp hz']
  have h := measureReal_mono (μ := μ) hsub measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
    (fun _ _ => measure_closedBall_lt_top.ne)] at h
  have hu : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_ne_top
  have hr : 0 < ε / 2 := half_pos hε
  have hR' : 0 ≤ R + 1 := by linarith
  simp only [B, Measure.addHaar_real_closedBall μ _ hr.le,
    Measure.addHaar_real_closedBall μ _ hR', Finset.sum_const, nsmul_eq_mul] at h
  rw [← mul_assoc, mul_le_mul_iff_of_pos_right hu] at h
  rw [← mul_pow, show 2 * (R + 1) * ε⁻¹ = (R + 1) / (ε / 2) by
    rw [div_div_eq_mul_div, div_eq_mul_inv, mul_comm (R + 1)],
    div_pow, le_div_iff₀ (pow_pos hr _)]
  exact h

end SarnakK.Hecke
