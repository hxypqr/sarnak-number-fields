module

public import SarnakK.CubeBody
public import SarnakK.IntegerBody
public import SarnakK.BallEnclosure

/-!
# Exact leading volume of centred integral cubes

Flatten the origin and increments, then use the lattice Riemann
sum on the single body defined by the vertex inequalities.
-/

@[expose] public section
noncomputable section
namespace SarnakK.KaiForms
open Filter Topology NumberField MeasureTheory PrimeClasses PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K)
local notation "dK" => Module.finrank ℚ K

def flatten (m : ℕ) : CubeSpace (𝓞 K) m ≃ (Axis dK m → ℤ) where
  toFun z a := match a.2 with
    | none => e z.1 a.1
    | some j => e (z.2 j) a.1
  invFun g := (e.symm (fun i => g (i,none)),fun j => e.symm (fun i => g (i,some j)))
  left_inv z := by
    change (e.symm (e z.1),fun j => e.symm (e (z.2 j))) = z
    simp
  right_inv g := by
    funext a
    rcases a with ⟨i,_ | j⟩
    · exact congrFun (e.apply_symm_apply (fun i => g (i,none))) i
    · exact congrFun (e.apply_symm_apply (fun i => g (i,some j))) i

variable {m : ℕ}

theorem corner_mesh (s : Finset (Fin m)) (i : Fin dK) (n : ℕ) (z : CubeSpace (𝓞 K) m) :
    corner s i (meshPoint (flatten e m) n z) = (e (vertex (𝓞 K) s z) i : ℝ) / n := by
  change (e z.1 i : ℝ) / n + (∑ j ∈ s, (e (z.2 j) i : ℝ) / n) =
    (e (z.1 + ∑ j ∈ s, z.2 j) i : ℝ) / n
  rw [map_add,Pi.add_apply,map_sum,Finset.sum_apply,Int.cast_add,Int.cast_sum,
    add_div,Finset.sum_div]

theorem parameters_mesh (n : ℕ) (hn : 0 < n) (z : CubeSpace (𝓞 K) m) :
    z ∈ (cubesIn (centredBox e n) m).image (parameters K _) ↔
      meshPoint (flatten e m) n z ∈ cubeBody dK m := by
  rw [parameter_image]
  unfold cubeBody
  simp only [Set.mem_ofPred_eq,mem_centredBox,Nat.floor_natCast,corner_mesh]
  refine forall_congr' fun s => forall_congr' fun i => ?_
  have h : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
  generalize e (vertex (𝓞 K) s z) i = a
  have he : a.natAbs ≤ n ↔ |a| ≤ (n : ℤ) := by rw [abs_le]; omega
  rw [he]
  norm_cast

theorem centred_count_nat (m : ℕ) :
    Tendsto (fun n : ℕ => (cubesIn (centredBox e n) m).card / (n : ℝ) ^ (dK * (m+1)))
      atTop (𝓝 (volume.real (cubeBody dK m))) := by
  have h := lattice_body_limit (flatten e m) (cubeBody dK m)
    (cubeBody_bounded _ _) (cubeBody_closed _ _).measurableSet (cubeBody_frontier _ _)
    (fun n => (cubesIn (centredBox e n) m).image (parameters K _)) (parameters_mesh e)
  simpa only [Finset.card_image_of_injective _ (parameters_inj K _),Axis,
    Fintype.card_prod,Fintype.card_option,Fintype.card_fin] using h

theorem centred_count (m : ℕ) :
    Tendsto (fun R : ℝ => (cubesIn (centredBox e R) m).card /
      (⌊R⌋₊ : ℝ) ^ (dK * (m+1))) atTop (𝓝 (volume.real (cubeBody dK m))) := by
  refine ((centred_count_nat e m).comp tendsto_nat_floor_atTop).congr' ?_
  filter_upwards with R
  have he : centredBox e (⌊R⌋₊ : ℝ) = centredBox e R := by
    ext x
    simp only [mem_centredBox,Nat.floor_natCast]
  simp only [Function.comp_apply]
  rw [he]

end SarnakK.KaiForms
