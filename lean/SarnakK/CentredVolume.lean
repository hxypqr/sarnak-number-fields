module

public import SarnakK.AffineClassBody
public import SarnakK.VolumeShape

/-!
# Geometric hypotheses for the fixed-class linear forms estimate

The empty family of forms supplies the density of one CRT class
among the integral cubes. The lattice limit for all cubes identifies
its leading constant with the actual Euclidean volume.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SarnakK.PrimeClasses
open KaiForms Filter Topology NumberField MeasureTheory PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K) {m : ℕ}
local notation "dK" => Module.finrank ℚ K

theorem centred_density (w : ℕ) (b : CubeSpace (𝓞 K) m) :
    Tendsto (fun R : ℝ => (latticeDomain K (centredBox e R) w b).card /
      (⌊R⌋₊ : ℝ) ^ (dK * (m+1))) atTop
      (𝓝 (volume.real (cubeBody dK m) / (classModulus w : ℝ) ^ (dK * (m+1)))) := by
  obtain ⟨C,hC,hc⟩ := cubeCount_lower e m
  have ht : Tendsto (fun R => centredSide R + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp centredSide_tendsto
  have hlo : CubeLower (centredBox e) m :=
    translate_lower (B := fun R => cube e (centredSide R + 1))
      ⟨C,hC,ht.eventually hc⟩ (centredOffset e)
  have hd := latticeDomain_density
    (translate_regular (growing_cube_regular e centredSide_tendsto) (centredOffset e)) hlo w b
  have h := hd.mul (centred_count e m)
  rw [one_div,inv_mul_eq_div] at h
  have hp := (tendsto_order.mp (centred_count e m)).1 _ (cubeBody_volume_pos dK m)
  refine h.congr' ?_
  filter_upwards [hp] with R hR
  have hn : ((cubesIn (centredBox e R) m).card : ℝ) ≠ 0 := by
    intro he
    rw [he,zero_div] at hR
    exact lt_irrefl _ hR
  exact div_mul_div_cancel₀ hn

theorem centred_geometry (w : ℕ) (b : CubeSpace (𝓞 K) m) :
    KaiVolumeGeometry K (centredBox e) w b classScale
      (fun R => volume.real (classBody e w b R)) := by
  have hq : (0 : ℝ) < classModulus w := Nat.cast_pos.mpr (classModulus_pos w)
  have ha := div_pos (cubeBody_volume_pos dK m) (pow_pos hq (dK * (m+1)))
  refine ⟨classScale_tendsto,volume_shape ha (centred_density e w b) ?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually (eventually_gt_atTop 0)] with R hr
  exact affineBody_volume _ hq (Nat.cast_pos.mpr hr)

/-- The fixed-class estimate, restricted to the centred domain. Both
the one-block and the two-block sums use the same physical scale.
This is the remaining external prime-counting input here. -/
def CentredCounts (m : ℕ) : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ b : CubeSpace (𝓞 K) m,
    KaiVolumeCounts K (centredBox e) w b classScale
      (fun R => volume.real (classBody e w b R))

theorem CentredCounts.input (h : CentredCounts e m) :
    KaiVolumeInput K (centredBox e) m :=
  fun w hw b => ⟨_,_,centred_geometry e w b,h w hw b⟩

end SarnakK.PrimeClasses
