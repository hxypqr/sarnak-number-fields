module

public import SarnakK.CharBridgePlaneSolve
public import SarnakK.CharBridgePlaneInverse

/-! # The controlled quotient-frame theorem in every relative weight -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Plane
open Module

variable {I J : Type} [Fintype I] [Fintype J]
variable {w : I → ℕ} {v : J → ℕ} {m l : ℕ} {A : Matrix I J ℚ}

theorem controlled (L : ∀ l, Slice w v A m l) {b : ℕ} (s : ℕ)
    (hi : Fintype.card I ≤ b) (hn : ∀ i j, (A i j).num.natAbs ≤ b)
    (hd : ∀ i j, (A i j).den ≤ b) : (frame L).Controlled s (control b) := by
  refine ⟨control_pos _,?_,?_,?_,?_,?_⟩
  · exact (Fintype.card_le_of_injective _ (Subtype.val_injective (p := (L 0).Free))).trans
      (hi.trans (le_control b))
  · intro l _ x r hr hx a
    obtain ⟨M,hM,_,h⟩ := (L l).inverse hi hn hd
    change |(L l).read x a| ≤ _
    rw [h]
    exact dot_size (a := M ((L l).mark a)) hi (hM _) hr hx
  · intro l _ x r hr hx i
    change |(L l).write x i| ≤ _
    rw [Slice.write_apply]
    split
    · exact hx _
    simpa using hr
  · intro l _ x q hx a
    obtain ⟨M,_,hM,h⟩ := (L l).inverse hi hn hd
    change Denom _ ((L l).read x a)
    rw [h]
    exact dot_denom (a := M ((L l).mark a)) (hM _) hx
  intro l _ x q hx i
  change Denom _ ((L l).write x i)
  rw [Slice.write_apply]
  split
  · exact hx _
  exact ⟨0,by simp⟩

end Plane

/-- The quotient coordinates have bounded rational height. Each section
is an inclusion of selected standard directions of the prescribed weight.
Above that weight the selected subtype is empty. -/
theorem linear_planes : LinearPlanes := by
  refine ⟨Plane.control,Plane.control_tower,?_⟩
  intro I J _ _ b s m w v A hi _ hn hd
  let L (l : ℕ) := Classical.choice (Plane.slice_exists w v A m l)
  exact ⟨fun l => (L l).Axis,fun _ => inferInstance,Plane.frame L,
    Plane.controlled L s hi hn hd,Plane.quotient L⟩

end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport