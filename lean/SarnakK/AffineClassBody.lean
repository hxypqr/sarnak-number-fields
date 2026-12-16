module

public import SarnakK.AffineBody
public import SarnakK.CentredCount

/-!
# The actual affine domain of each residue class

The CRT modulus acts by scalar multiplication in integral
coordinates. The bound on the ambient box holds for the entire
real domain and not just for its integral points.
-/

@[expose] public section
noncomputable section
namespace SarnakK.KaiForms
open Filter Topology NumberField PrimeClasses PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K) {m : ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Axis dK m → ℝ)

def realParameters (z : CubeSpace (𝓞 K) m) : E :=
  fun i => (flatten e m z i : ℝ)

theorem realParameters_affine (b z : CubeSpace (𝓞 K) m) (q : ℕ) :
    realParameters e (b + (q : 𝓞 K) • z) =
      realParameters e b + (q : ℝ) • realParameters e z := by
  have h (x y : 𝓞 K) (i : Fin dK) :
      (e (x + (q : 𝓞 K) * y) i : ℝ) = (e x i : ℝ) + (q : ℝ) * (e y i : ℝ) := by
    rw [← nsmul_eq_mul,map_add,Pi.add_apply,map_nsmul,Pi.smul_apply,nsmul_eq_mul]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  funext a
  rcases a with ⟨i,_ | j⟩
  · exact h b.1 z.1 i
  · exact h (b.2 j) (z.2 j) i

def classBody (w : ℕ) (b : CubeSpace (𝓞 K) m) (R : ℝ) : Set E :=
  affineBody (realParameters e b) (classModulus w : ℝ) (⌊R⌋₊ : ℝ)

theorem mem_classBody (w : ℕ) (b z : CubeSpace (𝓞 K) m)
    (R : ℝ) (hr : 0 < ⌊R⌋₊) :
    realParameters e z ∈ classBody e w b R ↔ z ∈ latticeDomain K (centredBox e R) w b := by
  let y := b + (classModulus w : 𝓞 K) • z
  have he : centredBox e (⌊R⌋₊ : ℝ) = centredBox e R := by
    ext x
    simp only [mem_centredBox,Nat.floor_natCast]
  have hf : meshPoint (flatten e m) ⌊R⌋₊ y =
      (⌊R⌋₊ : ℝ)⁻¹ • (realParameters e b + (classModulus w : ℝ) • realParameters e z) := by
    rw [← realParameters_affine]
    funext i
    rw [meshPoint,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul]
    rfl
  have ht := parameters_mesh e ⌊R⌋₊ hr y
  rw [he,parameter_image,hf] at ht
  rw [mem_latticeDomain]
  exact ht.symm

theorem classBody_box (w : ℕ) (b : CubeSpace (𝓞 K) m) :
    ∀ᶠ R : ℝ in atTop, ∀ x ∈ classBody e w b R, ∀ i, |x i| ≤ (3 * ⌊R⌋₊ : ℕ) := by
  have ht : Tendsto (fun R : ℝ => (⌊R⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop ‖realParameters e b‖)] with R hr hb x hx i
  have hq : (1 : ℝ) ≤ classModulus w := by
    exact_mod_cast (show 1 ≤ classModulus w from classModulus_pos _)
  have h (a) : |realParameters e b a| ≤ (⌊R⌋₊ : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ a).trans hb
  push_cast
  exact affineBody_coord hq hr h hx i

end SarnakK.KaiForms
