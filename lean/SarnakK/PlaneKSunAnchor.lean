module

public import SarnakK.PlaneKSunRows

/-!
# Fixing coordinates while retaining many quadruples

For a relation embedded in X × Y, one fibre over Y meets enough X
vertices to retain the square of the original density on restricting
the first coordinate. This can be iterated with different embeddings.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
namespace Sun

variable {G : Type} [AddCommGroup G] [Fintype G] {k d n : ℕ}

section Fibre

variable {I X Y : Type} [Fintype X] [Fintype Y]

theorem fibre_square (A : Finset I) (f : I → X) :
    A.card^2 ≤ Fintype.card X * ∑ i ∈ A, (A.filter fun j => f j = f i).card := by
  let u (x : X) := (A.filter fun j => f j = x).card
  have hm : (A : Set I).MapsTo f (↑(Finset.univ : Finset X) : Set X) :=
    fun _ _ => Finset.mem_univ _
  have he : (∑ i ∈ A, u (f i)) = ∑ x, (u x)^2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => u x) (fun i hi => congrArg u
      (Finset.mem_filter.mp hi).2),Finset.sum_const,smul_eq_mul,sq]
  change A.card^2 ≤ Fintype.card X * ∑ i ∈ A, u (f i)
  rw [he,Finset.card_eq_sum_card_fiberwise hm]
  simpa only [Pi.one_apply,one_mul,one_pow,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
    using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (1 : X → ℕ) u

theorem anchor [Nonempty Y] (A : Finset I) (f : I → X) (g : I → Y)
    (hinj : ∀ i ∈ A, ∀ j ∈ A, f i = f j → g i = g j → i = j) :
    ∃ y : Y, ∃ B ⊆ A, A.card^2 ≤ Fintype.card X * (Fintype.card Y * B.card) ∧
      ∀ i ∈ B, ∃ j ∈ A, f j = f i ∧ g j = y := by
  let P (i : I) (y : Y) := ∃ j ∈ A, f j = f i ∧ g j = y
  let cell (y : Y) := A.filter fun i => P i y
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ (fun z => (cell z).card)
    Finset.univ_nonempty
  refine ⟨y,cell y,Finset.filter_subset _ _,?_,fun _ hi => (Finset.mem_filter.mp hi).2⟩
  have h (i : I) : (A.filter fun j => f j = f i).card ≤ (Finset.univ.filter (P i)).card := by
    apply Finset.card_le_card_of_injOn g
    · intro j hj
      obtain ⟨ha,hf⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,ha,hf,rfl⟩
    intro a ha b hb he
    obtain ⟨ha',hf⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb',hf'⟩ := Finset.mem_filter.mp hb
    exact hinj a ha' b hb' (hf.trans hf'.symm) he
  refine (fibre_square A f).trans (Nat.mul_le_mul_left _
    ((Finset.sum_le_sum fun i _ => h i).trans ?_))
  have hh := Finset.sum_le_sum hy
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hh
  refine le_trans ?_ hh
  simp only [cell,Finset.card_filter]
  rw [Finset.sum_comm]

end Fibre

end Sun
end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
