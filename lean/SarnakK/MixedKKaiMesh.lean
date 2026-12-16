module

public import SarnakK.MixedKKaiBoxes

/-!
# Coarse cells for taking a subbox

Two vertices in one cell differ by less than the mesh width in every
coordinate. The labels of the two adjacent vertices and the opposite
vertex therefore localize the origin of a parallelogram up to a thin shell.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai
open NumberField PrimeTransfer

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K) (N H : ℕ)

def grid (x : 𝓞 K) : 𝓞 K := e.symm fun i => e x i / (H : ℤ)

def labels := centredBox e (↑(N/H + 1) : ℝ)

theorem grid_mem (_hH : 0 < H) {x : 𝓞 K} (hx : x ∈ centredBox e N) :
    grid e H x ∈ labels e N H := by
  rw [mem_centredBox, Nat.floor_natCast] at hx
  rw [labels, mem_centredBox, Nat.floor_natCast, grid, e.apply_symm_apply]
  intro i
  rw [Int.natAbs_ediv, Int.natAbs_natCast]
  have h : (e x i).natAbs / H ≤ N / H := Nat.div_le_div_right (hx i)
  split <;> omega

theorem same_cell (hH : 0 < H) {x y : 𝓞 K} (h : grid e H x = grid e H y)
    (i : Fin (Module.finrank ℚ K)) :
    (e x i - e y i).natAbs < H := by
  have he : e x i / (H : ℤ) = e y i / (H : ℤ) :=
    congrFun (e.symm.injective h) i
  have hp : 0 < (H : ℤ) := by exact_mod_cast hH
  have hz := Int.emod_add_mul_ediv (e x i) (H : ℤ)
  rw [he] at hz
  have := Int.emod_add_mul_ediv (e y i) (H : ℤ)
  have := Int.emod_nonneg (e x i) hp.ne'
  have := Int.emod_nonneg (e y i) hp.ne'
  have := Int.emod_lt_of_pos (e x i) hp
  have := Int.emod_lt_of_pos (e y i) hp
  omega

def opposite (p q z : 𝓞 K) : Prop :=
  ∃ x y, grid e H x = p ∧ grid e H y = q ∧ x + y - z ∈ centredBox e N

theorem opposite_bounds (hH : 0 < H) (x y z : 𝓞 K) :
    let t := x + y - z
    (t ∈ centredBox e N → opposite e N H (grid e H x) (grid e H y) z) ∧
    (opposite e N H (grid e H x) (grid e H y) z →
      t ∈ centredBox e (↑(N+4*H) : ℝ)) := by
  refine ⟨fun h => ⟨x,y,rfl,rfl,h⟩, ?_⟩
  rintro ⟨u,v,hu,hv,h⟩
  rw [mem_centredBox, Nat.floor_natCast] at h ⊢
  intro i
  specialize h i
  simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply] at h ⊢
  have := same_cell e H hH hu i
  have := same_cell e H hH hv i
  omega

end SarnakK.PrimeClasses.Kai
