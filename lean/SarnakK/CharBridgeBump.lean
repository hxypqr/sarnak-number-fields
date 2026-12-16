module

public import SarnakK.Hecke

/-! # An explicit smooth prime cutoff with controlled transition width -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

def windowBump (w : ContDiffBump (1 : V)) (x : V) : ℝ :=
  ∏ v : InfinitePlace K, Real.smoothTransition
    ((w.rOut^2 - normAtPlace v (x-1)^2)/(w.rOut^2 - w.rIn^2))

theorem windowBump_nonneg (w : ContDiffBump (1 : V)) (x : V) :
    0 ≤ windowBump w x :=
  Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _

theorem windowBump_le_one (w : ContDiffBump (1 : V)) (x : V) :
    windowBump w x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _)
    (fun _ _ => Real.smoothTransition.le_one _)

omit [NumberField K] in
theorem windowBump_gap (w : ContDiffBump (1 : V)) : 0 < w.rOut^2 - w.rIn^2 := by
  have h := w.rIn_pos
  have h' := w.rIn_lt_rOut
  nlinarith

theorem windowBump_inner (w : ContDiffBump (1 : V)) {x : V} (hx : dist x 1 ≤ w.rIn) :
    windowBump w x = 1 := by
  rw [dist_eq_norm, norm_eq_sup'_normAtPlace] at hx
  refine Finset.prod_eq_one fun v hv => Real.smoothTransition.one_of_one_le ?_
  rw [Finset.sup'_le_iff] at hx
  have h := hx v hv
  rw [le_div_iff₀ (windowBump_gap w),one_mul]
  exact sub_le_sub_left (pow_le_pow_left₀ (normAtPlace_nonneg _ _) h 2) _

theorem windowBump_outer (w : ContDiffBump (1 : V)) {x : V} (hx : w.rOut ≤ dist x 1) :
    windowBump w x = 0 := by
  rw [dist_eq_norm, norm_eq_sup'_normAtPlace] at hx
  obtain ⟨v,hv,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun v : InfinitePlace K => normAtPlace v (x-1))
  rw [he] at hx
  refine Finset.prod_eq_zero hv (Real.smoothTransition.zero_of_nonpos ?_)
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ w.rOut_pos.le hx 2)) (windowBump_gap w).le

end SarnakK.PrimeTransfer