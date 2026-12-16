module

public import SarnakK.HeckeBridgeCentralMap
public import SarnakK.HeckeBridgeProjection
public import SarnakK.HeckeBridgeRegular

/-!
# Averaging and vertical projection preserve regularity in the quotient metric
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

open Vertical AddCircle
local notation "𝕋" => AddCircle (1:ℝ)
variable {Γ : Subgroup G} {Λ : Subgroup H}

variable [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] [PseudoMetricSpace H]
    {e : Coordinates K} {N u L M : ℕ} {F : ↥(cube e N) → G ⧸ Γ → ℝ}

namespace CentralLine
variable (Z : CentralLine Γ)

def Length (L : ℕ) := ∀ t : ℝ, dist 1 (Z.z t) ≤ L*|t|

theorem motion (h : Z.Length L) (hf : Regular e N u Γ F)
    (v : ↥(cube e N)) (x : G ⧸ Γ) (t : 𝕋) :
    |F v x - F v (Z.shift.act t x)| ≤ (u:ℝ)*L*‖t‖ := by
  obtain ⟨_,q,_,_,k,_,B,hB⟩ := hf
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨s,rfl,he,_⟩ := circle_representative t
  rw [Z.act_coe]
  refine (hB v v rfl (fun _ => Iff.rfl) a (Z.z s*a)).trans ?_
  rw [sub_self,norm_zero,zero_add,mul_assoc]
  have ht := h s
  rw [he] at ht
  have hd : dist a (Z.z s * a) = dist 1 (Z.z s) := by
    simpa only [one_mul] using (dist_mul_right (1:G) (Z.z s) a)
  rw [hd]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

theorem continuous (h : Z.Length L) (hf : Regular e N u Γ F)
    (v : ↥(cube e N)) (x : G ⧸ Γ) :
    Continuous (fun t => F v (Z.shift.act t x)) := by
  apply LipschitzWith.continuous (K := ⟨(u:ℝ)*L,by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq,dist_eq_norm,norm_sub_rev]
  have ht := Z.motion h hf v (Z.shift.act t x) (s-t)
  rwa [← Z.shift.add,sub_add_cancel] at ht

theorem project_lip (h : Z.Length L) (hf : Regular e N u Γ F)
    (v : ↥(cube e N)) (x y : G) (k : ℤ) :
    ‖Z.shift.project k (F v) (x : G ⧸ Γ) - Z.shift.project k (F v) (y : G ⧸ Γ)‖ ≤
      u * dist x y := by
  refine Z.shift.project_variation k (Z.continuous h hf _ _) (Z.continuous h hf _ _) ?_
  obtain ⟨_,q,_,_,_,_,_,hB⟩ := hf
  intro t
  obtain ⟨s,rfl,_⟩ := circle_representative t
  rw [Z.act_coe,Z.act_coe]
  refine (hB v v rfl (fun _ => Iff.rfl) _ _).trans_eq ?_
  rw [sub_self,norm_zero,zero_add,Z.central s x,Z.central s y,dist_mul_right]

end CentralLine
namespace CentralMap

variable (c : CentralMap Γ Λ)

/-- The infimum distance over the two fibres is bounded by M times
the distance in H. Minimizers need not exist. -/
def MetricLift (M : ℕ) := ∀ x y : H, ∀ A : ℝ,
  (∀ a b, c.π a = x → c.π b = y → A ≤ dist a b) → A ≤ M * dist x y

theorem regular (h : c.line.Length L) (hm : c.MetricLift M) (hf : Regular e N u Γ F) :
    Regular e N (u*(1+M)) Λ (fun v => c.descend (F v)) := by
  have hcont := c.line.continuous h hf
  obtain ⟨hb,q,hq,hq',k,hk,B,hB⟩ := hf
  have hu : u ≤ u*(1+M) := Nat.le_mul_of_pos_right _ (by positivity)
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr (hq.trans_le hq')
  refine ⟨fun v x => c.line.shift.average_norm (hb v) _,q,hq,hq'.trans hu,
    k,hk.trans hu,B,?_⟩
  intro v w hv hw x y
  let A := |c.descend (F v) (x : H ⧸ Λ) - c.descend (F w) (y : H ⧸ Λ)|
  let d := ‖pt e N v.val - pt e N w.val‖
  have he : A / u - d ≤ M * dist x y := by
    apply hm
    rintro a b rfl rfl
    rw [sub_le_iff_le_add',div_le_iff₀ hu',mul_comm]
    unfold A
    rw [← proj_mk,← proj_mk,descend_proj,descend_proj]
    apply c.line.shift.average_variation (hcont _ _) (hcont _ _)
    intro t
    obtain ⟨s,rfl,_⟩ := circle_representative t
    rw [c.line.act_coe,c.line.act_coe]
    refine (hB v w hv hw _ _).trans_eq ?_
    rw [c.line.central s a,c.line.central s b,dist_mul_right]
  rw [sub_le_iff_le_add',div_le_iff₀ hu',mul_comm] at he
  refine he.trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change d + _ ≤ _ * (d + _)
  nlinarith only [dist_nonneg (x := x) (y := y),
    mul_nonneg (Nat.cast_nonneg M) (show 0 ≤ d from norm_nonneg _)]

end CentralMap
end Lifting
end SarnakK.PrimeTransfer.MarkWave
