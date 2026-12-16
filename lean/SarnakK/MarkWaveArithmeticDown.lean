module

public import SarnakK.MarkWaveFlagDelete
public import SarnakK.MarkWaveLawShift

/-!
# Rational flags are closed under the canonical central quotient
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle
open NumberField Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]
    {S : Bundle K G B} {d k s : ℕ}
    {U : Bundle.Flag e S (d+1) k s}

local notation "π" => U.line.quotientMap.π
local notation "F" => U.descend (Nat.le_mul_of_pos_left k (Nat.succ_pos 1))
local notation "C" => MarkWave.conjugateCost k s k

theorem Flag.Arithmetic.lower_down (h : U.Arithmetic) :
    let _ := U.line.quotientMap.quotMetric
    ∀ x : G ⧸ U.line.subgroup, min 1 ‖(F).space.coord x‖ ≤ C * dist 1 x := by
  intro _ x
  have h₀ : (0:ℝ) < C := Nat.cast_pos.mpr (MarkWave.conjugateCost_pos _ _ _)
  rw [← div_le_iff₀' h₀]
  apply U.line.quotientMap.lower
  intro a b ha hb
  have he : π (b*a⁻¹) = x := by rw [map_mul,map_inv,ha,hb,inv_one,mul_one]
  rw [div_le_iff₀' h₀,← he]
  have hd : dist 1 (b*a⁻¹) = dist a b := by
    simpa only [one_mul,inv_mul_cancel_right] using (dist_mul_right (1:G) (b*a⁻¹) a).symm
  exact (min_le_min le_rfl (U.projected_norm _)).trans ((h.lower _).trans_eq (by rw [hd]))

theorem Flag.Arithmetic.down (h : U.Arithmetic) :
    let _ := U.line.quotientMap.quotMetric
    (F).Arithmetic := by
  let _ := U.line.quotientMap.quotMetric
  have hk : k ≤ 2*k := by omega
  refine {
    pos := h.pos.trans_le hk
    degree_pos := by
      rintro (i|j)
      · exact h.degree_pos (.inl i)
      exact h.degree_pos (.inr j.castSucc)
    law := (h.law.project π U.indices_inj U.projected_coord U.projected_lift).mono le_rfl hk
    lattice := ?_
    reps := ?_
    diameter := ?_
    size := ?_
    lower := fun x => (h.lower_down x).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (conjugate_mono hk)) dist_nonneg) }
  · obtain ⟨m,hm,hm',hl⟩ := h.lattice
    exact ⟨m,hm.trans hk,hm',hl.project U.line.quotientMap U.projected_coord U.projected_lift⟩
  · intro x
    obtain ⟨x,rfl⟩ := U.line.quotientMap.onto x
    obtain ⟨a,z,hz,he,ha⟩ := h.reps x
    exact ⟨π a,π z,U.line.quotientMap.maps z hz,by rw [he,map_mul],
      (U.projected_norm _).trans (ha.trans (Nat.cast_le.mpr hk))⟩
  · intro x y
    obtain ⟨x,rfl⟩ := U.line.quotientMap.onto x
    obtain ⟨y,rfl⟩ := U.line.quotientMap.onto y
    exact (U.line.quotientMap.upper x y).trans (h.diameter _ _)
  intro x
  obtain ⟨a,rfl,ha⟩ := U.projected_lift_norm x
  rw [← map_one π]
  exact (U.line.quotientMap.upper _ _).trans ((h.size _).trans
    (mul_le_mul (Nat.cast_le.mpr hk) ha (norm_nonneg _) (Nat.cast_nonneg _)))

theorem RationalFlag.closed (e : Coordinates K) (s : ℕ) : Tag.Closed (RationalFlag e s) := by
  intro G B _ _ _ _ S d n k U h
  exact Flag.Arithmetic.down (U := U) h

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle
