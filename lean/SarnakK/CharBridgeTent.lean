module

public import SarnakK.CharBridgeTorus

/-! # A local tent on the logarithmic torus -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

namespace ArchPeriod
variable (R : ArchPeriod K)

def ball (r : ℝ) : Set R.Torus := R.project '' {x : Vˣ | ‖x.val - 1‖ < r}

theorem ball_open (r : ℝ) : IsOpen (R.ball r) := by
  have ho : IsOpenMap R.project := QuotientGroup.isOpenMap_coe (N:=R.periods)
  exact ho _ (isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const)

def heights (r : ℝ) (z : R.Torus) : Set ℝ :=
  {w | ∃ x : Vˣ, R.project x = z ∧ w = max 0 (r - ‖x.val-1‖)}

def tent (r : ℝ) (z : R.Torus) := sSup (R.heights r z)

theorem heights_nonempty (r : ℝ) (z : R.Torus) : (R.heights r z).Nonempty := by
  obtain ⟨x,_,hx⟩ := R.representatives z
  exact ⟨_,x,hx,rfl⟩

theorem heights_bounded (r : ℝ) (z : R.Torus) : BddAbove (R.heights r z) := by
  refine ⟨max 0 r,?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact max_le_max le_rfl (sub_le_self _ (norm_nonneg _))

theorem le_tent (r : ℝ) (x : Vˣ) :
    max 0 (r - ‖x.val-1‖) ≤ R.tent r (R.project x) :=
  le_csSup (R.heights_bounded r _) ⟨x,rfl,rfl⟩

theorem tent_nonneg (r : ℝ) (z : R.Torus) : 0 ≤ R.tent r z := by
  obtain ⟨x,_,rfl⟩ := R.representatives z
  exact (le_max_left _ _).trans (R.le_tent r x)

theorem tent_le {r : ℝ} (hr : 0 ≤ r) (z : R.Torus) : R.tent r z ≤ r := by
  refine csSup_le (R.heights_nonempty r z) ?_
  rintro _ ⟨x,_,rfl⟩
  exact max_le hr (sub_le_self _ (norm_nonneg _))

theorem tent_ball {r : ℝ} {z : R.Torus} (h : R.tent r z ≠ 0) : z ∈ R.ball r := by
  by_contra hn
  apply h
  refine le_antisymm (csSup_le (R.heights_nonempty r z) ?_) (R.tent_nonneg r z)
  rintro _ ⟨x,hx,rfl⟩
  exact max_le le_rfl (sub_nonpos.mpr (not_lt.mp (fun ht => hn ⟨x,ht,hx⟩)))

theorem tent_half {r : ℝ} {z : R.Torus} (h : z ∈ R.ball (r/2)) : r/2 ≤ R.tent r z := by
  obtain ⟨x,hx,rfl⟩ := h
  change ‖x.val-1‖ < r/2 at hx
  exact le_trans (by linarith : r/2 ≤ r - ‖x.val-1‖) ((le_max_right _ _).trans (R.le_tent r x))

theorem tent_right {r : ℝ} (hr : r ≤ 1) (u : Vˣ) (z : R.Torus) :
    R.tent r z ≤ R.tent r (R.project u * z) + 2 * ‖u.val - 1‖ := by
  have hn := add_nonneg (R.tent_nonneg r (R.project u*z)) (by positivity : 0 ≤ 2 * ‖u.val-1‖)
  refine csSup_le (R.heights_nonempty r z) ?_
  rintro _ ⟨x,hx,rfl⟩
  refine max_le hn ?_
  by_cases ht : ‖x.val-1‖ < r
  · have hx' : ‖x.val‖ ≤ 2 := by
      have h := norm_add_le (x.val-1) (1 : V)
      rw [sub_add_cancel,norm_one] at h
      linarith
    have hz : ‖(u*x).val-1‖ ≤ 2*‖u.val-1‖ + ‖x.val-1‖ := by
      rw [Units.val_mul,show u.val*x.val-1=(u.val-1)*x.val+(x.val-1) by ring]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hx' (norm_nonneg _)).trans_eq
        (mul_comm _ _))
    rw [← hx,← map_mul]
    have hu := (le_max_right _ _).trans (R.le_tent r (u*x))
    linarith
  exact (sub_nonpos.mpr (not_lt.mp ht)).trans hn

end ArchPeriod
end SarnakK.PrimeTransfer
