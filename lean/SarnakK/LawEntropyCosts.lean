module

public import SarnakK.LawEntropyCostLog
public import SarnakK.LawEntropyBlock

/-!
# Summing the slot prices across stages and across every possible suffix
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw.EntropyGrid.Chain
open NumberField Hecke Seed CellLaw EntropyScale Filter Topology
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ} {B : Chain P G u}

private theorem lt_count (j l : ℕ) (hj : j < l) (s : Fin (width u)) :
    j*width u + s.val < l * width u := by
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ (show j+1 ≤ l from hj))
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left s.isLt _

variable (h : B.Cheap)

include h

theorem Cheap.prefix_price (j : ℕ) (hj : j < EntropyScale.early u) :
    Real.log (B.price j) ≤ 48 * u * Real.log u := by
  rw [B.log_price]
  refine (Finset.sum_le_sum (g := fun _ => 8*u)
    (fun s _ => h.early _ (lt_count j (EntropyScale.early u) hj s))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hu := B.one
  exact (mul_le_mul_of_nonneg_right (width_le B.log) (by positivity :
    0 ≤ 8*u)).trans_eq (by ring)

theorem Cheap.level_price (j : ℕ) (hj : j < depth u) :
    Real.log (B.price j) ≤ width u * (3*u^15) := by
  rw [B.log_price]
  refine (Finset.sum_le_sum (g := fun _ => 3*u^15)
    (fun s _ => h.all _ (lt_count j (depth u) hj s))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

omit h in
theorem total_power (hu : 1818 ≤ u) (hl : 1 ≤ Real.log u) :
    slotCount u * (3*u^15) ≤ u^18 := by
  have hu' : 1 ≤ u := by linarith
  refine (mul_le_mul_of_nonneg_right (count_le hu' hl) (by positivity :
    0 ≤ 3*u^15)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ u^17 by positivity)]

theorem Cheap.total_price (hu : 1818 ≤ u) (j : ℕ) (hj : j ≤ depth u) :
    ∑ i ∈ Finset.range j, Real.log (B.price i) ≤ u^18 := by
  refine (Finset.sum_le_sum (fun i hi => h.level_price i
    ((Finset.mem_range.mp hi).trans_le hj))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right (width u) hj))
    (by positivity)).trans (total_power hu B.log)

theorem Cheap.any_price (hu : 1818 ≤ u) (j : ℕ) (hj : j < depth u) :
    Real.log (B.price j) ≤ u^18 := by
  have h₁ : width u ≤ slotCount u := Nat.le_mul_of_pos_left _
    (show 1 ≤ depth u by exact_mod_cast stages B.one)
  exact (h.level_price j hj).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁)
    (by positivity)).trans (total_power hu B.log))

theorem Cheap.block_price (hu : 1818 ≤ u) (a l : ℕ) (hl : a+l ≤ slotCount u)
    (b : (B.block a l).Tuple) : (B.block a l).penalty b ≤ slow u := by
  let T := fun s : Fin l => B.slot (a+s)
  refine (slots_penalty T b).trans ?_
  rw [slow,← Real.log_le_iff_le_exp (Finset.prod_pos
    (fun s _ => zero_lt_one.trans_le (T s).cost_one))]
  rw [Real.log_prod (fun s _ => (zero_lt_one.trans_le (T s).cost_one).ne')]
  refine (Finset.sum_le_sum (g := fun _ => 3*u^15)
    (fun s _ => h.all _ ((Nat.add_lt_add_left s.isLt a).trans_le hl))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show l ≤ slotCount u by omega))
    (by positivity)).trans (total_power hu B.log)

theorem Cheap.cap (hu : 1818 ≤ u) {M g : ℝ} (hM : 0 < M)
    (j : ℕ) (hj : j ≤ depth u) :
    Real.log ((B.plan M g).cap j) ≤ Real.log M + 2 * u^18 := by
  change Real.log (M * ∏ i ∈ Finset.range j, (B.price i)^2) ≤ _
  have hp (i : ℕ) := zero_lt_one.trans_le (B.price_one i)
  rw [Real.log_mul hM.ne' (Finset.prod_pos
    (fun i _ => pow_pos (hp i) 2)).ne',Real.log_prod (fun i _ => (pow_pos (hp i) 2).ne')]
  simp only [Real.log_pow,Nat.cast_ofNat,← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.total_price hu j hj) (by norm_num))

end SarnakK.OrdinaryLaw.EntropyGrid.Chain
