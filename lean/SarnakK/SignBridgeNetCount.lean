module

public import SarnakK.SignBridgePairCount

/-!
# Counting one principal lattice by a bounded residue section
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

open NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {C : Type} [AddCommGroup C] {π : 𝓞 K →+ C} {e : Coordinates K} {D : ℕ}

def offset (e : Coordinates K) (D : ℕ) := e.symm fun _ => (D:ℤ)

theorem offset_apply (e : Coordinates K) (D : ℕ) (i : Fin dK) : e (offset e D) i = (D:ℤ) :=
  congrFun (e.apply_symm_apply _) i

structure SectionAt (e : Coordinates K) (π : 𝓞 K →+ C) (D : ℕ) where
  lift : C → 𝓞 K
  residue : ∀ r, π (lift r) = r
  size : ∀ r i, (e (lift r) i).natAbs ≤ D

variable [Fintype C]

theorem SectionAt.card_upper (s : SectionAt e π D) (q : ℕ) :
    (net e q π).card * Fintype.card C ≤ (q+2*D)^dK := by
  rw [← card_cube e,← Finset.card_univ,← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun z => z.1 + offset e D + s.lift z.2) ?_ ?_
  · intro z hz
    apply (mem_cube_coords e _ _).mpr
    intro i
    have hx := (mem_cube_coords e _ _).mp (mem_net.mp (Finset.mem_product.mp hz).1).1 i
    have hu := s.size z.2 i
    rw [map_add,map_add,Pi.add_apply,Pi.add_apply,offset_apply]
    omega
  intro x hx y hy he
  obtain ⟨_,hx'⟩ := mem_net.mp (Finset.mem_product.mp hx).1
  obtain ⟨_,hy'⟩ := mem_net.mp (Finset.mem_product.mp hy).1
  have hr := congrArg π he
  simp only [map_add,hx',hy',s.residue,zero_add,add_right_inj] at hr
  dsimp only at he
  rw [hr] at he
  exact Prod.ext (add_right_cancel (add_right_cancel he)) hr

theorem SectionAt.card_lower (s : SectionAt e π D) {m q : ℕ} (hm : m+2*D ≤ q) :
    m^dK ≤ (net e q π).card * Fintype.card C := by
  let w x := π (x + offset e D)
  rw [← card_cube e,← Finset.card_univ,← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun x => (x + offset e D - s.lift (w x),w x)) ?_ ?_
  · intro x hx
    refine Finset.mem_product.mpr ⟨mem_net.mpr ⟨?_,?_⟩,Finset.mem_univ _⟩
    · rw [mem_cube_coords]
      intro i
      have hu := s.size (w x) i
      have hv := (mem_cube_coords e _ _).mp hx i
      rw [map_sub,map_add,Pi.sub_apply,Pi.add_apply,offset_apply]
      omega
    · rw [map_sub,s.residue,sub_eq_zero]
  intro x hx y hy he
  have ha := congrArg Prod.fst he
  have hb : w x = w y := congrArg Prod.snd he
  dsimp only at ha
  rw [hb] at ha
  exact add_right_cancel (sub_left_inj.mp ha)

end SarnakK.DifferenceLaw
