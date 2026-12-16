module

public import SarnakK.SignBridgeAnchorPower
public import SarnakK.SignBridgeNetCount

/-!
# Placing lattice anchors for the torus of side four times the box
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

open NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {C : Type} [AddCommGroup C] {π : 𝓞 K →+ C} {e : Coordinates K} {D : ℕ}

theorem SectionAt.anchors (s : SectionAt e π D) {N q : ℕ} (hq : 0 < q)
    (hN : 2*N+4*D ≤ q) :
    Anchored (cube e N) (reduceMod K q).toAddMonoidHom π (draw e hq π)
      (net e N π).card := by
  let S := net e N π
  let I := Fin S.card × C
  let u : Fin S.card ≃ ↥S := (Finset.equivFin S).symm
  let w := offset e (2*D)
  let z (a : I) := (u a.1).val + w - s.lift (π w) + s.lift (-a.2)
  have hz (a : I) : π (z a) = -a.2 := by
    simp only [z,map_add,map_sub,s.residue,(mem_net.mp (u a.1).property).2,zero_add,
      sub_self]
  have hi : Function.Injective z := by
    intro a b he
    have hr : a.2 = b.2 := neg_injective (by rw [← hz,← hz,he])
    unfold z at he
    rw [hr] at he
    exact Prod.ext (u.injective (Subtype.ext
      (add_right_cancel (sub_left_inj.mp (add_right_cancel he))))) hr
  have hc (a : I) i : 0 ≤ e (z a) i ∧ e (z a) i < ((N+4*D:ℕ):ℤ) := by
    have hx := (mem_cube_coords e _ _).mp (mem_net.mp (u a.1).property).1 i
    have hu := s.size (π w) i
    have ht := s.size (-a.2) i
    simp only [z,map_add,map_sub,Pi.sub_apply,Pi.add_apply,show e w i = _ from offset_apply _ _ _]
    omega
  have hhit (a : I) : z a ∈ cube e q :=
    (mem_cube_coords _ _ _).mpr fun i => by have := hc a i; omega
  refine ⟨draw_injective e hq π,fun a => -(reduceMod K q (z a)),?_,?_⟩
  · exact fun a b he => hi (injective_cube e q (hhit a) (hhit b) (neg_injective he))
  intro a x hx
  have hzx : z a + x ∈ cube e q := by
    rw [mem_cube_coords]
    intro i
    rw [map_add,Pi.add_apply]
    have ht := hc a i
    have hu := (mem_cube_coords e _ _).mp hx i
    omega
  constructor
  · rintro ⟨i,he⟩
    have ht : i.val = z a + x := injective_cube e q (mem_net.mp i.property).1 hzx
      (by rw [map_add]; exact neg_add_eq_iff_eq_add.mp he)
    have hp := (mem_net.mp i.property).2
    rw [ht,map_add,hz] at hp
    exact (neg_add_eq_zero.mp hp).symm
  · intro he
    refine ⟨⟨z a + x,mem_net.mpr ⟨hzx,?_⟩⟩,?_⟩
    · rw [map_add,hz,he,neg_add_cancel]
    · change -(reduceMod K q (z a)) + reduceMod K q (z a+x) = reduceMod K q x
      rw [map_add _ (z a) x,neg_add_cancel_left]

end SarnakK.DifferenceLaw
