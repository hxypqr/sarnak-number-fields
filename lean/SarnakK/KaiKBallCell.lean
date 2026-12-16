module

public import SarnakK.KaiKBallFrame

/-!
# Lattice counts on the two sides of the smoothing window
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators
open OrdinaryLaw Frequency Metric

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "M" => mixedEmbedding.mixedSpace K

namespace BallSieve.Frame

variable {e : Coordinates K} (B : Frame e) {n H : ℕ} {r : ℝ}

theorem width_nonneg (n H : ℕ) : 0 ≤ B.width n H :=
  div_nonneg (mul_nonneg B.c_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem volume_radius (hn : 0 < n) (r : ℝ) :
    volume.real {t | B.radius n t < r} =
      (n:ℝ)^dK * B.unitVol * (max r 0)^dK := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  by_cases hr : 0 < r
  · have hc : B.G (rawTime e 1) = 1 := (B.int _).trans (map_one _)
    have h : {t | B.radius n t < r} = coordBall B.G (rawTime e 1) n r := by
      ext t
      rw [mem_coordBall hc hn' hr,mem_ball]
      rfl
    rw [h,coordBall_volume _ _ hn' hr,max_eq_left hr.le,mul_pow]
    unfold unitVol
    ring
  have h : {t | B.radius n t < r} = ∅ :=
    Set.eq_empty_of_forall_notMem fun t ht => hr (lt_of_le_of_lt dist_nonneg ht)
  have hd : dK ≠ 0 := Module.finrank_pos.ne'
  rw [h,max_eq_right (le_of_not_gt hr),zero_pow hd,mul_zero,measureReal_empty]

theorem cells (hn : 0 < n) (hr : r ≤ 3) (hH : 1 ≤ H) :
    {t | B.radius n t < r - B.width n H} ⊆
      (⋃ z ∈ B.points n r, unitCell (e z)) ∧
    (⋃ z ∈ B.points n r, unitCell (e z)) ⊆
      {t | B.radius n t < r + B.width n H} := by
  have hstep (z : 𝓞 K) (t : V) (hz : t ∈ unitCell (e z)) :
      ‖t - rawTime e z‖ ≤ H := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact (cell_close hz i).trans (by exact_mod_cast hH)
  constructor
  · intro t ht
    let z := e.symm (fun i => ⌊t i⌋)
    have hz : t ∈ unitCell (e z) := mem_cell.mpr (e.apply_symm_apply _).symm
    refine Set.mem_iUnion₂.mpr ⟨z,(B.mem_points hn hr z).mpr ?_,hz⟩
    have he : ‖rawTime e z - t‖ ≤ H := by rw [norm_sub_rev]; exact hstep z t hz
    exact (B.step n H he).trans_lt (lt_sub_iff_add_lt.mp ht)
  intro t ht
  obtain ⟨z,hz,hzt⟩ := Set.mem_iUnion₂.mp ht
  exact (B.step n H (hstep z t hzt)).trans_lt
    (add_lt_add_left ((B.mem_points hn hr z).mp hz) _)

theorem sandwich (hn : 0 < n) (hH : 1 ≤ H) (hw : B.width n H ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1) :
    (n:ℝ)^dK * B.unitVol * (max (r-2*B.width n H) 0)^dK ≤
      (B.points n (r-B.width n H)).card ∧
    ((B.points n (r+B.width n H)).card:ℝ) ≤
      (n:ℝ)^dK * B.unitVol * (r+2*B.width n H)^dK := by
  have h₀ := B.width_nonneg n H
  let T (s : ℝ) := ⋃ z ∈ B.points n s, unitCell (e z)
  have hT (s : ℝ) : volume (T s) = (B.points n s).card :=
    tiles_volume e.toEquiv _
  have ht (s : ℝ) : volume.real (T s) = (B.points n s).card := by
    rw [measureReal_def,hT]
    simp
  rw [← ht,← ht]
  constructor
  · have hlo := (B.cells hn (show r-B.width n H ≤ 3 by linarith) hH).1
    rw [sub_sub,← two_mul] at hlo
    rw [← B.volume_radius hn]
    exact measureReal_mono hlo (by rw [hT]; finiteness)
  have hhi := (B.cells hn (show r+B.width n H ≤ 3 by linarith) hH).2
  rw [add_assoc,← two_mul] at hhi
  have ha : 0 < r+2*B.width n H := by positivity
  have hv := B.volume_radius hn (r+2*B.width n H)
  rw [max_eq_left ha.le] at hv
  rw [← hv]
  refine measureReal_mono hhi ?_
  intro h
  have hp := B.vol_pos
  have hu : 0 < volume.real {t | B.radius n t < r+2*B.width n H} := by rw [hv]; positivity
  simp [measureReal_def,h] at hu

end BallSieve.Frame
end SarnakK.PrimeClasses.Kai
