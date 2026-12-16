module

public import SarnakK.HeckeBridgeSmoothCosts

/-!
# Recover all boundary increments from positive-box smoothness
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

open OrdinaryLaw Malcev
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {b p : 𝓞 K} {n h L : ℕ} {B R : ℝ} {f : 𝓞 K → ℝ}
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "dK" => Module.finrank ℚ K

variable {G I : Type} [Group G] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]
    [Fintype I] {U : Subgroup (𝓞 K → G)} {X : G → I → ℝ}
    {g : 𝓞 K → G} {k C Q : ℕ}

/-- A smoothness bound on adjacent pairs entirely inside the
positive box. No increment starting at a zero coordinate is required. -/
def PositiveSmooth (e : Coordinates K) (L Q : ℕ) (g : 𝓞 K → G) :=
  ∀ t, PositiveBox e L t → ∀ j, PositiveBox e L (t+timeBasis e j) →
    dist (g (t+timeBasis e j)) (g t) ≤ (Q:ℝ) / L

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem coord_near {x : G} (h : ∀ x, min 1 ‖X x‖ ≤ C*dist 1 x)
    (hx : dist 1 x ≤ B) (hb : C*B < 1) : ‖X x‖ ≤ C*B := by
  have h₁ := (h x).trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
  exact (min_le_iff.mp h₁).resolve_left (not_le_of_gt hb)

theorem increment_dist (g : 𝓞 K → G) (t : 𝓞 K) (e : Coordinates K) (i : J) :
    dist 1 (increment e g i t) = dist (g (t+timeBasis e i)) (g t) := by
  rw [dist_comm,increment,← dist_mul_right _ _ (g t),inv_mul_cancel_right,one_mul]

theorem positive_increments (hs : PositiveSmooth e L Q g)
    (h : ∀ x, min 1 ‖X x‖ ≤ C*dist 1 x)
    (hq : C*Q < L) (j : J) :
    GridValues e X (L-1) (C*((Q:ℝ)/L)) (increment e g j) := by
  intro t ht
  refine coord_near h ?_ ?_
  · rw [increment_dist]
    apply hs t (box_weaken ht (Nat.sub_le _ _))
    exact box_weaken (box_step ht j) (by omega)
  rw [← mul_div_assoc,div_lt_one (by exact_mod_cast (show 0 < L by omega) : (0:ℝ) < L)]
  exact_mod_cast hq

omit [Group G] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] in
theorem threshold_large (hl : smoothThreshold d D k C Q ≤ L) :
    d+2 ≤ L ∧ C*Q < L ∧ d+1 ≤ L / shrink d D k C Q := by
  have hp : 0 < shrink d D k C Q := by unfold shrink; omega
  have he : d+2 ≤ (d+2)*shrink d D k C Q := Nat.le_mul_of_pos_right _ hp
  unfold smoothThreshold at hl
  refine ⟨by omega,by omega,(Nat.le_div_iff_mul_le hp).mpr ?_⟩
  exact (Nat.mul_le_mul_right _ (show d+1 ≤ d+2 from Nat.le_succ _)).trans
    ((Nat.le_add_right _ _).trans hl)

theorem closed_increments (hu : Bundle.HasGrades e U) (hg : g ∈ U)
    (hf : ∀ f ∈ U, Profile e X d f)
    (hs : PositiveSmooth e L Q g)
    (h : ∀ x, min 1 ‖X x‖ ≤ C*dist 1 x)
    (h' : ∀ x, dist 1 x ≤ k*‖X x‖)
    (hl : smoothThreshold d dK k C Q ≤ L) (t : 𝓞 K) (ht : ClosedBox e L t) (j : J) :
    dist (g (t+timeBasis e j)) (g t) ≤ (totalStep d dK k C Q : ℝ) / L := by
  obtain ⟨hl',hq,_⟩ := threshold_large hl
  have hlen : (L:ℝ) ≤ 2*((L-1:ℕ):ℝ) := by exact_mod_cast (show L ≤ 2*(L-1) by omega)
  have hb := GridValues.box (hf _ (increment_mem hu hg j)) (by omega : d+1 ≤ L-1)
    (by norm_num : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ C*((Q:ℝ)/L))
    (positive_increments hs h hq j) hlen t ht.raw
  rw [← increment_dist]
  refine (h' _).trans ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq ?_)
  rw [totalStep,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,box_cast,Nat.cast_ofNat]
  ring

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
