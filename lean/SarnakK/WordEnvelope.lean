module

public import SarnakK.ObservationBudget

/-!
# Removing the conditional law of the upper word

A record and a true word need not be functions of the fresh residues.
Maximize the *signed excess* of the common error over the two fitted
errors at each residue vector. The maximizing record and word now are
functions of this vector. Only the dictionary of records enters the
concentration bound. The number of possible true words has no cost.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open scoped BigOperators Classical

variable {I V J T : Type} [Fintype I] [Fintype V]

/-- Fitted values away from hits are irrelevant to both errors. -/
def excess (W : V → ℝ) (k A : V → I → ℝ) (Y : V → ℝ) : ℝ :=
  sites W (fun v => fit (k v) (fun _ => common (A v)) (Y v)) -
  4 * sites W (fun v => doubleFit (k v) (A v) (Y v)) -
  2 * sites W (fun v => fit (k v) (A v) (Y v))

theorem excess_at_hits (W : V → ℝ) (k A F : V → I → ℝ) (Y : V → ℝ)
    (hit : ∀ v i, k v i ≠ 0 → A v i = F v i) :
    excess W k A Y =
      sites W (fun v => fit (k v) (fun _ => common (A v)) (Y v)) -
      4 * sites W (fun v => doubleFit (k v) (F v) (Y v)) -
      2 * sites W (fun v => fit (k v) (F v) (Y v)) := by
  have h (v : V) : fit (k v) (A v) (Y v) = fit (k v) (F v) (Y v) := by
    refine Finset.expect_congr rfl fun i _ => ?_
    by_cases hi : k v i = 0
    · simp only [hi, zero_mul]
    · rw [hit v i hi]
  have h' (v : V) : doubleFit (k v) (A v) (Y v) = doubleFit (k v) (F v) (Y v) := by
    refine Finset.expect_congr rfl fun i _ => ?_
    by_cases hi : k v i = 0
    · simp only [hi, zero_mul]
    · rw [hit v i hi]
  simp only [excess, h, h']

def recordCost (M C b ε : ℝ) : ℝ :=
  384 * C * ε + 2 * (4 * (M * b) + 4 * (4*C)) * (M * Real.exp (-C / b))

variable [Nonempty I] [DecidableEq I] [Nonempty V] [Fintype J] [Nonempty J]
  [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]

/-- A single residue-only upper bound holds simultaneously for every
record and every true word. T can be the full real cube [-1,1]^V. -/
theorem word_envelope (W : V → ℝ) (r : ∀ i, V → Z i)
    (A : J → V → I → ℝ) (Y : T → V → ℝ) (hY : Continuous Y)
    {B L H C b ε : ℝ} (hL : 0 ≤ L)
    (hC : 0 < C) (hb : 0 < b) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hlog : Real.log (2 * Fintype.card J) ≤ Fintype.card I * ε^2)
    (hW : ∀ v, 0 ≤ W v) (hw : ∀ v, W v ≤ B)
    (hA : ∀ j v i, |A j v i| ≤ 1)
    (hsize : ∀ i, (Fintype.card (Z i) : ℝ) ≤ L)
    (hlen : ∀ i (x : Z i), ((Finset.univ.filter (fun v => x = r i v)).card : ℝ) ≤ H)
    (hoverlap : ∀ i j, i ≠ j → ∀ (x : Z i) (y : Z j),
      (Finset.univ.filter (fun v => x = r i v ∧ y = r j v)).card ≤ 1)
    (hs : B * L * H / Fintype.card V ≤ C)
    (hp : B * (L * L) / Fintype.card V ≤ Fintype.card I * b) :
    ∃ g : (∀ i, Z i) → ℝ,
      (𝔼 z, g z) ≤ recordCost (Fintype.card I) C b ε ∧
      ∀ z j t, excess W (markVector (residueHit r) z) (A j) (Y t) ≤ g z := by
  let D (z : ∀ i, Z i) (u : J × T) :=
    excess W (markVector (residueHit r) z) (A u.1) (Y u.2)
  have hmax (z : ∀ i, Z i) : ∃ u, ∀ x, D z x ≤ D z u := by
    have hj (j : J) : ∃ t, ∀ s, D z (j,s) ≤ D z (j,t) := by
      have hc : Continuous (fun t => D z (j,t)) := by
        simp only [D, excess, sites, fit, doubleFit, Fintype.expect_eq_sum_div_card]
        fun_prop
      obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
      exact ⟨t, fun s => ht (Set.mem_univ s)⟩
    choose t ht using hj
    obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ
      (fun j => D z (j,t j)) Finset.univ_nonempty
    exact ⟨(u,t u), fun x => (ht x.1 x.2).trans (hu x.1 (Finset.mem_univ _))⟩
  choose u hu using hmax
  refine ⟨fun z => D z (u z), ?_, fun z j t => hu z (j,t)⟩
  have h := observation_budget W r A (fun z => (u z).1) (fun z => A (u z).1)
    (fun z => Y (u z).2) hL hC hb he he' hlog hW hw hA hsize hlen hoverlap hs hp
    (fun _ _ _ _ => rfl)
  simp only [D, excess, Finset.expect_sub_distrib, ← Finset.mul_expect, recordCost]
  dsimp only at h
  linarith only [h]

end SarnakK.RecordFit
