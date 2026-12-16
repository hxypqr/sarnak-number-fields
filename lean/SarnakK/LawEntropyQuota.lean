module

public import SarnakK.LawEntropyRange
public import SarnakK.SlotWeights

/-!
# The quota and reverse density bounds for the selected cells

The nominal mass is sandwiched between the reciprocal mass of the
primes and twice that mass. Thus we can use the full interval of
dyadic lists, without another thinning after quantization.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw.EntropyGrid.Range
open NumberField Finset Hecke Seed CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} (B : Range P G)

theorem amount_eq (j : B.Cell) : P.amount G j.1 j.2 =
    ∑ p : B.Labels j, (norm (B.generator j p))⁻¹ := by
  rw [Source.amount,← Finset.sum_attach]
  rfl

theorem cell_eq (j : B.Cell) : cellMass B.Labels B.x j =
    ∑ _ : B.Labels j, (B.x j)⁻¹ := by
  rw [sum_const,card_univ,nsmul_eq_mul,cellMass,div_eq_mul_inv]

theorem cell_lo (j : B.Cell) : P.amount G j.1 j.2 ≤ cellMass B.Labels B.x j := by
  rw [B.amount_eq,B.cell_eq]
  exact sum_le_sum fun p _ => inv_anti₀ (B.x_pos j) (B.x_lower j p)

theorem cell_hi (j : B.Cell) : cellMass B.Labels B.x j ≤ 2 * P.amount G j.1 j.2 := by
  rw [B.amount_eq,B.cell_eq,Finset.mul_sum]
  apply sum_le_sum
  intro p _
  have hp := (B.x_pos j).trans_le (B.x_lower j p)
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (B.x_pos j) hp,one_mul]
  exact B.x_upper j p

theorem cell_small (j : B.Cell) : cellMass B.Labels B.x j ≤ B.v⁻¹ := by
  have h : P.amount G j.1 j.2 ≤ (P.c+2) / ((j.1.val : ℝ)+1) := by
    refine le_trans ?_ (P.upper j.1 (B.large.trans (B.lower j)))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  refine (B.cell_hi j).trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_)
  rw [← mul_div_assoc,← one_div,div_le_div_iff₀ (by positivity) B.pos,one_mul]
  exact B.sparse.trans ((Nat.cast_le.mpr (B.lower j)).trans (le_add_of_nonneg_right zero_le_one))

theorem quota : B.v ≤ ∑ j, cellMass B.Labels B.x j := by
  have hc := P.pos
  have hs : 0 < B.start := (by decide : 0 < 5).trans_le B.five
  calc
    _ ≤ P.c / 2 * ((B.doublings : ℝ) / 2) := by
      have he : 4 * B.v / P.c ≤ (B.doublings : ℝ) := Nat.le_ceil _
      linarith only [(div_le_iff₀ hc).mp he]
    _ ≤ P.c / 2 * (∑ i ∈ B.bands, 1 / ((i : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (dyadic_harmonic_Ico hs B.doublings) (by positivity)
    _ = ∑ i ∈ B.bands, P.c / 2 / ((i:ℝ)+1) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i ∈ B.bands, ∑ z ∈ P.keep G i, P.amount G i z :=
      sum_le_sum fun i hi => P.sum_keep G i (B.large.trans (mem_Ico.mp hi).1)
    _ = ∑ j : B.Cell, P.amount G j.1 j.2 := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_coe_sort]
      exact (Finset.sum_coe_sort B.bands (fun i => ∑ z ∈ P.keep G i, P.amount G i z)).symm
    _ ≤ _ := sum_le_sum fun j _ => B.cell_lo j

theorem density (j : B.Cell) :
    B.x j / (Fintype.card (B.Labels j) : ℝ) ≤ 2 * bins K C L * B.stop / P.c := by
  have hc := P.pos
  have hb := bins_pos K C L
  have ht := (mem_filter.mp j.2.property).2.trans (B.cell_lo j)
  have h : ((j.1.val:ℝ) + 1) ≤ B.stop := by exact_mod_cast B.upper j
  calc
    _ = (cellMass B.Labels B.x j)⁻¹ := by rw [cellMass,inv_div]
    _ ≤ (P.threshold C L j.1)⁻¹ := inv_anti₀ (P.threshold_pos j.1) ht
    _ = 2 * bins K C L * ((j.1.val:ℝ)+1) / P.c := by
      unfold Source.threshold
      field_simp
    _ ≤ _ := by gcongr

end SarnakK.OrdinaryLaw.EntropyGrid.Range
