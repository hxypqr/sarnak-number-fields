module

public import SarnakK.HeckeBridgeTransportTable

/-!
# The relative lower central sequence of a rational target subgroup
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
variable {G H D : Type} [Group G] [Group H]

open scoped commutatorElement
open Subgroup

/-- Stage j of the relative sequence HU_j in the ambient path group. -/
def relative (H : Subgroup G) (j : ℕ) := H ⊔ (⊤ : Subgroup G).lowerCentralSeries j

variable (V : Subgroup G)

@[simp] theorem relative_zero : relative V 0 = ⊤ := by simp [relative]

theorem relative_stop [Group.IsNilpotent G] {n : ℕ} (hn : Group.nilpotencyClass G ≤ n) :
    relative V n = V := by
  rw [relative,lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hn,sup_bot_eq]

theorem le_relative (j : ℕ) : V ≤ relative V j := le_sup_left

theorem relative_anti : Antitone (relative V) := by
  intro i j h
  exact sup_le_sup_left ((⊤ : Subgroup G).lowerCentralSeries_antitone h) _

theorem relative_map (f : G →* G) (hf : V.map f ≤ V) (j : ℕ) :
    (relative V j).map f ≤ relative V j := by
  rw [relative,Subgroup.map_sup,map_lowerCentralSeries]
  exact sup_le_sup hf (Subgroup.lowerCentralSeries_mono j le_top)

theorem relative_commutator (j : ℕ) :
    ⁅relative V j,relative V j⁆ ≤ relative V (j+1) := by
  let N := (⊤ : Subgroup G).lowerCentralSeries (j+1)
  have hN : N.Normal := inferInstance
  have hn : N ≤ relative V (j+1) := le_sup_right
  have hv : V ≤ relative V (j+1) := le_sup_left
  apply commutator_le.mpr
  intro a ha b hb
  obtain ⟨x,hx,c,hc,rfl⟩ := mem_sup_of_normal_right.mp ha
  obtain ⟨y,hy,d,hd,rfl⟩ := mem_sup_of_normal_right.mp hb
  have hc' : ⁅c,y*d⁆ ∈ N := commutator_mem_commutator hc (mem_top _)
  have hd' : ⁅x,d⁆ ∈ N := by
    have he : ⁅d,x⁆ ∈ N := commutator_mem_commutator hd (mem_top _)
    simpa only [commutatorElement_inv] using N.inv_mem he
  have he : ⁅x,y⁆ ∈ V := by
    rw [commutatorElement_def]
    exact V.mul_mem (V.mul_mem (V.mul_mem hx hy) (V.inv_mem hx)) (V.inv_mem hy)
  have h : ⁅x*c,y*d⁆ = (x * ⁅c,y*d⁆ * x⁻¹) * (⁅x,y⁆ * (y * ⁅x,d⁆ * y⁻¹)) := by
    simp only [commutatorElement_def]
    group
  rw [h]
  exact (relative V _).mul_mem (hn (hN.conj_mem _ hc' x))
    ((relative V _).mul_mem (hv he) (hn (hN.conj_mem _ hd' y)))

end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
