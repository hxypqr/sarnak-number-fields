module

public import SarnakK.RaisingBridgeContrast

/-!
# Overlap kernel on an actual block of residue observations

Each point contributes the size of its residue alphabet to exactly
one row. With one residue fixed, averaging the other residue gives
the normalized size of the fixed row.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped Classical

variable {V D : Type} [Fintype V] {R : D → Type} [∀ d, Fintype (R d)]

def uniformResidue (R : D → Type) [∀ d, Fintype (R d)] (d : D) (_ : R d) : ℝ :=
  (Fintype.card (R d) : ℝ)⁻¹

variable (q : ∀ d, V → R d)

def rowMark (d : D) (r : R d) (v : V) : ℝ :=
  if q d v = r then (Fintype.card (R d) : ℝ) else 0

def blockOverlap (d j : D) (r : R d) (s : R j) : ℝ :=
  if d = j then 0 else (∑ v, rowMark q d r v * rowMark q j s v) / Fintype.card V

structure BlockCounts {V D : Type} [Fintype V] {R : D → Type} [∀ d, Fintype (R d)]
    (q : ∀ d, V → R d) (A C : ℝ) : Prop where
  hA : 0 ≤ A
  hC : 0 ≤ C
  single : ∀ d r,
    (Fintype.card (R d) : ℝ) * (Finset.univ.filter (fun v => q d v = r)).card ≤
      C * Fintype.card V
  pair : ∀ d j, d ≠ j → ∀ r s,
    (Fintype.card (R d) : ℝ) * Fintype.card (R j) *
      (Finset.univ.filter (fun v => q d v = r ∧ q j v = s)).card ≤ A * Fintype.card V

omit [Fintype V] in
theorem rowMark_nonneg (d : D) (r : R d) (v : V) : 0 ≤ rowMark q d r v := by
  unfold rowMark
  split <;> positivity

omit [Fintype V] in
theorem rowMark_mean (d : D) (v : V) :
    ∑ r, uniformResidue R d r * rowMark q d r v = 1 := by
  let _ : Nonempty (R d) := ⟨q d v⟩
  have hn : 0 < (Fintype.card (R d) : ℝ) := by positivity
  simp [uniformResidue,rowMark,mul_ite,hn.ne']

theorem rowMark_sum (d : D) (r : R d) :
    (∑ v, rowMark q d r v) =
    (Fintype.card (R d) : ℝ) * (Finset.univ.filter (fun v => q d v = r)).card := by
  rw [mul_comm]
  simp only [rowMark,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem rowMark_pair (d j : D) (r : R d) (s : R j) :
    (∑ v, rowMark q d r v * rowMark q j s v) =
    (Fintype.card (R d) : ℝ) * Fintype.card (R j) *
      (Finset.univ.filter (fun v => q d v = r ∧ q j v = s)).card := by
  rw [mul_comm (_ * _ : ℝ)]
  simp only [rowMark,ite_mul,zero_mul,mul_ite,mul_zero,← ite_and, and_comm,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

variable [Nonempty V] {A C : ℝ}

theorem BlockCounts.mean (h : BlockCounts q A C) (d j : D) (r : R d) :
    ∑ s, uniformResidue R j s * blockOverlap q d j r s ≤ C := by
  by_cases hd : d = j
  · simpa [blockOverlap,hd] using h.hC
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  simp only [blockOverlap,ite_eq_right hd,← mul_div_assoc,← Finset.sum_div,
    div_le_iff₀ hn,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) (h.single d r)
  rw [← rowMark_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_left_comm (uniformResidue R j _) (rowMark q d r v),
    ← Finset.mul_sum,rowMark_mean,mul_one]

def BlockCounts.kernel (h : BlockCounts q A C) : ResidueKernel (uniformResidue R) where
  K := blockOverlap q
  A := A
  C := C
  hA := h.hA
  hC := h.hC
  nonneg := by
    intro d j r s
    unfold blockOverlap
    split
    · exact le_rfl
    exact div_nonneg (Finset.sum_nonneg fun v _ =>
      mul_nonneg (rowMark_nonneg q _ _ _) (rowMark_nonneg q _ _ _)) (by positivity)
  bounded := by
    intro d j r s
    unfold blockOverlap
    split
    · exact h.hA
    rename_i hd
    rw [rowMark_pair,div_le_iff₀ (by positivity)]
    exact h.pair d j hd r s
  symmetric := by
    intro d j r s
    simp only [blockOverlap,eq_comm (a := j) (b := d),mul_comm (rowMark q j s _)]
  diagonal := by simp [blockOverlap]
  mean := h.mean q

end SarnakK.PrimeTransfer
