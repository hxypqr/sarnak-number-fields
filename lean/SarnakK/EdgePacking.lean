module

public import SarnakK.CharBridgeVolume

/-!
# A volume comparison from separated translates in a real chart
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Frequency
open MeasureTheory CompactFourier
open scoped Classical BigOperators ComplexConjugate

open Metric

theorem small_chart_packing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u : E} {δ ε m : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (h : ∀ s : Finset E, (↑s : Set E) ⊆ closedBall u δ →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < dist x y) → (s.card : ℝ)*m ≤ 1) :
    m ≤ (ε/δ) ^ Module.finrank ℝ E := by
  let d := Module.finrank ℝ E
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let ν : Measure E := Measure.addHaar
  have : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  have hp : 0 < ν.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos ν 0 zero_lt_one).ne' measure_ball_ne_top
  by_contra! hb
  have hm := (by positivity : 0 < (ε/δ)^d).trans hb
  have grow (n : ℕ) : ∃ s : Finset E, (↑s : Set E) ⊆ closedBall u δ ∧
      s.card = n ∧ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < dist x y) := by
    induction n with
    | zero => exact ⟨∅,by simp,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨s,hs,hsn,hsep⟩ := ih
      have hn : ¬ (closedBall u δ ⊆ ⋃ y ∈ s, closedBall y ε) := by
        intro hcov
        have hv := (measureReal_mono (μ:=ν) hcov
          (s.finite_toSet.isCompact_biUnion (fun y _ => isCompact_closedBall y ε)).measure_lt_top.ne).trans
          (measureReal_biUnion_finset_le s _)
        simp only [Measure.addHaar_real_closedBall ν _ hδ.le,
          Measure.addHaar_real_closedBall ν _ hε.le,Finset.sum_const,nsmul_eq_mul] at hv
        rw [← mul_assoc,mul_le_mul_iff_of_pos_right hp] at hv
        have hn' : (1:ℝ) ≤ s.card*(ε/δ)^d := by
          rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hδ _),one_mul]
          exact hv
        have hn₀ : 0 < (s.card:ℝ) := by
          by_contra! hne
          exact not_lt_of_ge hn' ((mul_nonpos_of_nonpos_of_nonneg hne
            (by positivity)).trans_lt zero_lt_one)
        exact not_lt_of_ge (h s hs hsep) (hn'.trans_lt (mul_lt_mul_of_pos_left hb hn₀))
      obtain ⟨x,hx,hout⟩ := Set.not_subset.mp hn
      have hd (y) (hy : y ∈ s) : ε < dist x y :=
        lt_of_not_ge fun hd => hout (Set.mem_iUnion₂_of_mem hy (mem_closedBall.mpr hd))
      have hm' : x ∉ s := fun hx' => hε.not_ge (by simpa using (hd x hx').le)
      refine ⟨insert x s,?_,by rw [Finset.card_insert_of_notMem hm',hsn],?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset hx hs
      · intro a ha b hh hab
        rcases Finset.mem_insert.mp ha with rfl|ha'
        · exact hd b ((Finset.mem_insert.mp hh).resolve_left hab.symm)
        rcases Finset.mem_insert.mp hh with rfl|hh'
        · rw [dist_comm]
          exact hd a ha'
        exact hsep a ha' b hh' hab
  obtain ⟨n,hn⟩ := exists_nat_gt (1/m)
  obtain ⟨s,hs,hsn,hsep⟩ := grow n
  apply (not_lt_of_ge (h s hs hsep))
  rw [hsn]
  exact (div_lt_iff₀ hm).mp hn

end SarnakK.Frequency
