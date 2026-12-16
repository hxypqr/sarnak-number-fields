module

public import SarnakK.HeckeBridgeRelativeFields
public import SarnakK.HeckeBridgeLogLinear

/-!
# The relative filtration of projected polynomial paths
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

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

open Transport
variable {r q W C Z N V : ℕ} {x y : 𝓞 K → B}

variable {b j l m : ℕ}

theorem in_range (hx : x ∈ S.image) (t : 𝓞 K) : x t ∈ S.φ.range := by
  obtain ⟨f,_,he⟩ := hx
  exact ⟨f t,he t⟩

namespace SubgroupModel

theorem image_le (Y : SubgroupModel F b) : Y.T.image ≤ S.image := by
  rintro _ ⟨f,hf,he⟩
  exact ⟨_,Y.inc.paths _ hf,fun t => (Y.inc.projection _).trans (he t)⟩

variable (Y : SubgroupModel F b) (ha : F.Arithmetic)

def stage (l : ℕ) : Subgroup (𝓞 K → B) where
  carrier := {x | x ∈ S.image ∧ ∃ y ∈ Y.T.image,
    ∀ t i, F.baseWeight i ≤ l → F.logPoint (x t) i = F.logPoint (y t) i}
  one_mem' := ⟨S.image.one_mem,1,Y.T.image.one_mem,fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro x a ⟨hx,y,hy,he⟩ ⟨ha',b,hb,hf⟩
    refine ⟨S.image.mul_mem hx ha',y*b,Y.T.image.mul_mem hy hb,?_⟩
    intro t i hi
    simp only [Pi.mul_apply]
    apply sub_eq_zero.mp
    rw [ha.logPoint_change (m := l) (in_range hx t) (in_range (Y.image_le hy) t)
      (in_range ha' t) (in_range (Y.image_le hb) t) (fun j hj => he t j hj.le)
      (fun j hj => hf t j hj.le) hi,he t i hi,hf t i hi,sub_self,sub_self,zero_add]
  inv_mem' := by
    rintro x ⟨hx,y,hy,he⟩
    refine ⟨S.image.inv_mem hx,y⁻¹,Y.T.image.inv_mem hy,?_⟩
    intro t i hi
    exact ha.logPoint_inv (m := l+1) (in_range hx t) (in_range (Y.image_le hy) t)
      (fun j hj => he t j (Nat.le_of_lt_succ hj)) i (Nat.lt_succ_of_le hi)

theorem stage_sub (l : ℕ) : Y.stage ha (l+1) ≤ Y.stage ha l := by
  rintro _ ⟨hx,y,hy,he⟩
  exact ⟨hx,y,hy,fun t i hi => he t i (Nat.le_succ_of_le hi)⟩

theorem stage_inside (l : ℕ) : Y.T.image ≤ Y.stage ha l :=
  fun x hx => ⟨Y.image_le hx,x,hx,fun _ _ _ => rfl⟩

theorem stage_start : Y.stage ha 0 = S.image := by
  apply le_antisymm (fun _ h => h.1)
  intro x hx
  refine ⟨hx,1,Y.T.image.one_mem,fun _ i hi => ?_⟩
  exact ((ha.degree_pos (.inl i)).not_ge hi).elim

theorem stage_end : Y.stage ha s = Y.T.image := by
  apply le_antisymm _ (Y.stage_inside ha _)
  rintro x ⟨hx,y,hy,he⟩
  have eq : x = y := by
    funext t
    have hr : F.logPoint (x t) = F.logPoint (y t) := funext fun i => he t i (F.base_bound i)
    rw [← ha.exp_log (in_range hx t),hr,ha.exp_log (in_range (Y.image_le hy) t)]
  exact eq.symm ▸ hy

theorem stage_restrict {l : ℕ} (N : ℕ) (P : Finset (𝓞 K)) (a : ↥P)
    (r : PrimeAlphabet P a) (hx : x ∈ Y.stage ha l) :
    restrict e N P a r x ∈ Y.stage ha l := by
  obtain ⟨hx,y,hy,he⟩ := hx
  exact ⟨image_stable F.grades ⟨x,hx,rfl⟩,_,image_stable Y.V.grades ⟨y,hy,rfl⟩,fun t => he _⟩

end SubgroupModel
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
