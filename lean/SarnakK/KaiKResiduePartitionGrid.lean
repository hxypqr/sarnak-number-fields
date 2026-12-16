module

public import SarnakK.KaiKResiduePartitionDefs

/-! # The disjoint grid of complete subcubes of a translated integer cube -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw Hecke MeasureTheory ColourMatrix Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
local notation "J" => Fin (Module.finrank ℚ K)

namespace CellGrid

variable {e : Coordinates K} {z x : R} {l L : ℕ}

def grid (e : Coordinates K) (z : R) (l L : ℕ) : Finset R :=
  (cube e (l/L)).image fun v => z + L • v

theorem card_cell (e : Coordinates K) (z : R) (l : ℕ) :
    (cell e z l).card = l^dK := by
  rw [cell,Finset.card_image_of_injective _ (add_right_injective z),card_cube]

theorem centre (e : Coordinates K) (z : R) (hL : 0 < L) : z ∈ cell e z L := by
  rw [cell_iff,sub_self,mem_cube_coords]
  intro i
  simpa using hL

theorem digit_sum {a b : ℤ} (ha : 0 ≤ a ∧ a < ↑(l/L : ℕ)) (hb : 0 ≤ b ∧ b < (L:ℤ)) :
    0 ≤ (L:ℤ)*a+b ∧ (L:ℤ)*a+b < l := by
  have hh : (L:ℤ)*↑(l/L : ℕ) ≤ l := by exact_mod_cast Nat.mul_div_le l L
  have hm := mul_le_mul_of_nonneg_left (show a+1 ≤ ↑(l/L : ℕ) by omega) (Int.natCast_nonneg L)
  rw [mul_add,mul_one] at hm
  exact ⟨add_nonneg (mul_nonneg (Int.natCast_nonneg _) ha.1) hb.1, by omega⟩

set_option maxHeartbeats 500000
set_option Elab.async false

theorem tile_sub {e : Coordinates K} {z t : R} {l L : ℕ} (ht : t ∈ grid e z l L) : cell e t L ⊆ cell e z l := by
  unfold grid at ht
  unfold cell
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨L • v + u, ?_, (add_assoc _ _ _).symm⟩
  apply (mem_cube_coords e l _).mpr
  intro i
  simp only [map_add,Pi.add_apply,map_nsmul,Pi.smul_apply]
  simp only [nsmul_eq_mul]
  exact digit_sum (l := l) (L := L) (a := e v i) (b := e u i)
    ((mem_cube_coords e (l/L) v).mp hv i) ((mem_cube_coords e L u).mp hu i)

theorem union_sub (e : Coordinates K) (z : R) (l L : ℕ) :
    (grid e z l L).biUnion (fun t => cell e t L) ⊆ cell e z l := by
  intro x hx
  obtain ⟨t,ht,htx⟩ := Finset.mem_biUnion.mp hx
  exact tile_sub (e := e) (z := z) (l := l) (L := L) (t := t) ht htx

theorem unique_index {a b u v : R} (hu : u ∈ cube e L) (hv : v ∈ cube e L)
    (he : L • a + u = L • b + v) : a = b := by
  apply e.injective
  funext i
  have hh := congrArg (fun y => e y i) he
  simp only [map_add,Pi.add_apply,map_nsmul,Pi.smul_apply] at hh
  simp only [nsmul_eq_mul] at hh
  have hu' := (mem_cube_coords e _ _).mp hu i
  have hv' := (mem_cube_coords e _ _).mp hv i
  rcases lt_trichotomy (e a i) (e b i) with h|h|h
  · have h' := mul_le_mul_of_nonneg_left (show e a i+1 ≤ e b i by omega) (Int.natCast_nonneg L)
    rw [mul_add,mul_one] at h'
    omega
  · exact h
  have h' := mul_le_mul_of_nonneg_left (show e b i+1 ≤ e a i by omega) (Int.natCast_nonneg L)
  rw [mul_add,mul_one] at h'
  omega

theorem disjoint (e : Coordinates K) (z : R) (l L : ℕ) :
    (grid e z l L : Set R).PairwiseDisjoint (fun t => cell e t L) := by
  intro a ha b hb hab
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hb
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hy
  rw [add_assoc,add_assoc] at he
  have hp := unique_index hv hu (add_left_cancel he)
  exact hab (by rw [hp])

theorem card_grid (e : Coordinates K) (z : R) (l : ℕ) (hL : 0 < L) :
    (grid e z l L).card = (l/L)^dK := by
  have hi : Function.Injective (fun v : R => z + L • v) := by
    intro a b he
    have hz : (0:R) ∈ cube e L := by
      rw [mem_cube_coords]
      intro i
      simpa using hL
    exact unique_index hz hz (by rw [add_zero,add_zero]; exact add_left_cancel he)
  rw [grid,Finset.card_image_of_injective _ hi,card_cube]

theorem card_union (e : Coordinates K) (z : R) (l : ℕ) (hL : 0 < L) :
    ((grid e z l L).biUnion (fun t => cell e t L)).card = (l/L*L)^dK := by
  rw [Finset.card_biUnion (disjoint e z l L)]
  simp only [card_cell,Finset.sum_const,smul_eq_mul,card_grid e z l hL,mul_pow]

end CellGrid

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
