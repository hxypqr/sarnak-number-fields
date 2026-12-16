module

public import SarnakK.CharBridgeTransition
public import SarnakK.CharBridgeSmoothProduct
public import SarnakK.CharBridgeBump
public import SarnakK.RaisingBridgeStripBump

/-! # The thin cutoff has polynomially bounded derivatives -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke NumberField.mixedEmbedding
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem strip_gap_bound (A : BallSupply K) (u : ℕ) :
    ((stripBump A u).rOut^2 - (stripBump A u).rIn^2)⁻¹ ≤
      (4/A.r^2)*((u:ℝ)+1)^4 := by
  have hr := A.pos
  have hp : 0 < ((u:ℝ)+1)^4 := by positivity
  have hu : (1:ℝ) ≤ ((u:ℝ)+1)^4 := one_le_pow₀ (by simp)
  have h₁ : A.r/(2*((u:ℝ)+1)^4) ≤ A.r - stripInner A u := by
    rw [stripInner,le_sub_comm,max_le_iff]
    constructor
    · rw [le_sub_comm]
      exact (div_le_div_of_nonneg_left hr.le (by norm_num : (0:ℝ) < 2)
        (by linarith : (2:ℝ) ≤ 2*((u:ℝ)+1)^4)).trans (by linarith)
    · apply sub_le_sub_left
      rw [stripWidth,div_le_div_iff₀ (by positivity) hp]
      nlinarith [A.small]
  have h₂ : A.r ≤ (stripBump A u).rOut + (stripBump A u).rIn := by
    change A.r ≤ (stripInner A u + A.r)/2 + stripInner A u
    linarith [le_max_left (A.r/2) (A.r-stripWidth u) |>.trans_eq (rfl : _ = stripInner A u)]
  have h₃ : A.r/(4*((u:ℝ)+1)^4) ≤ (stripBump A u).rOut - (stripBump A u).rIn := by
    change _ ≤ (stripInner A u + A.r)/2 - stripInner A u
    have he : A.r/(4*((u:ℝ)+1)^4) = (A.r/(2*((u:ℝ)+1)^4))/2 := by field_simp; ring
    linarith
  have h₄ : A.r/(4*((u:ℝ)+1)^4)*A.r ≤ (stripBump A u).rOut^2 - (stripBump A u).rIn^2 :=
    (mul_le_mul h₃ h₂ hr.le ((by positivity : 0 ≤ A.r/(4*((u:ℝ)+1)^4)).trans h₃)).trans_eq
      (by ring)
  refine (inv_anti₀ (by positivity) h₄).trans_eq ?_
  field_simp

theorem place_square_smooth (v : InfinitePlace K) :
    ContDiff ℝ ∞ (fun x : V => normAtPlace v (x-1)^2) := by
  rcases v.isReal_or_isComplex with hv | hv
  · simp_rw [normAtPlace_apply_of_isReal hv]
    apply ContDiff.norm_sq (𝕜:=ℝ)
    fun_prop
  · simp_rw [normAtPlace_apply_of_isComplex hv]
    apply ContDiff.norm_sq (𝕜:=ℝ)
    fun_prop

theorem strip_smooth (A : BallSupply K) :
    PolySmooth (fun u => windowBump (stripBump A u)) := by
  have hr := A.pos
  have hf : PolySmooth (fun (u : ℕ) (_ : V) => (stripBump A u).rOut^2) := by
    apply PolySmooth.param (A:=1) (m:=0) le_rfl
    intro u
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_zero,one_mul]
    exact pow_le_one₀ (stripBump A u).rOut_pos.le ((stripBump_inside A u).trans A.small).le
  have hg : PolySmooth (fun (u : ℕ) (_ : V) =>
      ((stripBump A u).rOut^2 - (stripBump A u).rIn^2)⁻¹) := by
    refine PolySmooth.param (A:=4/A.r^2) (m:=4) ?_ ?_
    · rw [one_le_div (by positivity)]
      nlinarith [A.small]
    intro u
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (windowBump_gap _))]
    exact strip_gap_bound A u
  unfold windowBump
  simp_rw [div_eq_mul_inv]
  exact PolySmooth.prod (fun v _ =>
    ((hf.sub (PolySmooth.fixed (place_square_smooth v))).mul hg).transition)

end SarnakK.PrimeTransfer