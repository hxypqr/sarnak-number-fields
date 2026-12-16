module

public import SarnakK.SlotScale
public import SarnakK.LawEntropyRetention

/-!
# Uniformly summable information and mark errors

Multiplying by the stage count before taking the fourth root lets
us use the reciprocal bounds in the two slot ranges directly.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw.EntropyScale
open Filter Topology CellLaw
open scoped BigOperators

def depth (u : ℝ) := ⌈100 * u⌉₊
def early (u : ℝ) := ⌈100 * Real.log u⌉₊
def width (u : ℝ) := ⌈5 * Real.log u⌉₊

def mark (r : ℝ) := Real.sqrt (4 * Real.sqrt (12 * r))

def earlyBound (u : ℝ) := Real.sqrt (Real.sqrt (192 * 606 / (Real.log u)^4))
def lateBound (u : ℝ) := Real.sqrt (Real.sqrt (192 / u))
def infoBound (u : ℝ) := 2 * Real.sqrt (1 / u) + u * Real.exp (-u/10)

def total (u : ℝ) := Real.exp 1 * (101 * earlyBound u + lateBound u) + 101 * infoBound u

variable {u : ℝ}

theorem early_le (hl : 1 ≤ Real.log u) : (early u : ℝ) ≤ 101 * Real.log u := by
  unfold early
  linarith only [hl, Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 * Real.log u)]

theorem depth_le (hu : 1 ≤ u) : (depth u : ℝ) ≤ 101 * u := by
  unfold depth
  linarith only [hu, Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 * u)]

theorem depth_le_count (hl : 1 ≤ Real.log u) : depth u ≤ slotCount u := by
  have h : (1 : ℝ) ≤ (width u : ℝ) :=
    (by linarith : 1 ≤ 5 * Real.log u).trans (Nat.le_ceil _)
  exact Nat.le_mul_of_pos_right _ (show 1 ≤ width u by exact_mod_cast h)

theorem early_le_depth (hu : 1 ≤ u) : early u ≤ depth u :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_left (le_trans (Real.log_le_sub_one_of_pos
    (zero_lt_one.trans_le hu)) (by linarith)) (by norm_num))

theorem mark_le {x r t : ℝ} (hx : 0 ≤ x) (h : 192 * x^4 * r ≤ t) :
    x * mark r ≤ Real.sqrt (Real.sqrt t) := by
  rw [← Real.sqrt_sq hx,mark,← Real.sqrt_mul (sq_nonneg x)]
  refine Real.sqrt_le_sqrt ?_
  rw [← mul_assoc,← Real.sqrt_sq (show 0 ≤ x^2 * 4 by positivity),
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith only [h])

theorem early_mark (hl : 1 ≤ Real.log u) {r : ℝ}
    (h : r ≤ 606 / (Real.log u)^8) : early u * mark r ≤ 101 * earlyBound u := by
  calc
    _ ≤ 101 * Real.log u * mark r := mul_le_mul_of_nonneg_right (early_le hl)
      (Real.sqrt_nonneg _)
    _ = 101 * (Real.log u * mark r) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (mark_le (zero_le_one.trans hl) ?_) (by norm_num)
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
      have hlog := zero_lt_one.trans_le hl
      field_simp

theorem late_mark (hu : 1 ≤ u) (hl : 1 ≤ Real.log u) {r : ℝ}
    (h : r ≤ 1 / (slotCount u : ℝ)^5) : depth u * mark r ≤ lateBound u := by
  have hn := slotCount_lower hu hl
  have hp : 0 < (slotCount u : ℝ) := (zero_lt_one.trans_le hu).trans_le hn
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (depth_le_count hl))
    (Real.sqrt_nonneg _)) (mark_le hp.le ?_)
  calc
    _ ≤ 192 * (slotCount u : ℝ)^4 * (1 / (slotCount u : ℝ)^5) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 192 / (slotCount u : ℝ) := by field_simp
    _ ≤ _ := by gcongr

theorem width_lower (hu : 1 ≤ u) : u^3 ≤ (2:ℝ)^(width u) := by
  have hlog := Real.log_nonneg hu
  have hu' := zero_lt_one.trans_le hu
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have h : 3/5 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hw : 5 * Real.log u ≤ (width u : ℝ) := Nat.le_ceil _
  push_cast
  nlinarith [mul_le_mul hw h (by norm_num) (by positivity)]

theorem info (hu : 1 ≤ u) {g : ℝ} (hg : u ≤ g) :
    depth u * infoCharge g (width u) ≤ 101 * infoBound u := by
  have hu' := zero_lt_one.trans_le hu
  refine le_trans (mul_le_mul_of_nonneg_right (depth_le hu) (infoCharge_nonneg _ _)) ?_
  rw [mul_assoc,infoCharge,infoBound,mul_add,mul_left_comm u]
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hu'.le)) (by norm_num)
  rw [← Real.sqrt_sq hu'.le,← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu'.le]
  refine Real.sqrt_le_sqrt ?_
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hu']
  simpa [pow_succ] using width_lower hu

theorem total_nonneg (hu : 1 ≤ u) : 0 ≤ total u := by
  unfold total infoBound earlyBound lateBound
  positivity

theorem total_limit : Tendsto total atTop (𝓝 0) := by
  have hi : Tendsto (fun u : ℝ => 1/u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have he : Tendsto earlyBound atTop (𝓝 0) := by
    have h₁ : Tendsto (fun u : ℝ => 192*606 / (Real.log u)^4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ (0:ℕ))).comp
        Real.tendsto_log_atTop)
    simpa only [Real.sqrt_zero] using! h₁.sqrt.sqrt
  have hl : Tendsto lateBound atTop (𝓝 0) := by
    have h₁ : Tendsto (fun u : ℝ => 192/u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [Real.sqrt_zero] using! h₁.sqrt.sqrt
  have h₀ : Tendsto (fun x : ℝ => x / 10) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have ht : Tendsto (fun u : ℝ => u * Real.exp (-u/10)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h₀).const_mul (10:ℝ)
    simp only [Function.comp_def,pow_one,mul_zero,← mul_assoc,← neg_div] at h
    convert h using 1
    ext x
    ring
  have ha : Tendsto infoBound atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero,add_zero] using!
      (hi.sqrt.const_mul (2:ℝ)).add ht
  simpa only [mul_zero,add_zero] using!
    (((he.const_mul (101:ℝ)).add hl).const_mul (Real.exp 1)).add (ha.const_mul (101:ℝ))

end SarnakK.OrdinaryLaw.EntropyScale
