module

public import SarnakK.RowBridgeDecode
public import SarnakK.Transversal
public import SarnakK.WordTiles

/-!
# The block offset and address after an arbitrary lattice shift
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory RecordFit
open scoped Classical BigOperators BoundedContinuousFunction

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
open PrimeTransfer

variable (e : Coordinates K) {H : ℕ} (hH : 0 < H)

theorem aligned_modulus_ne (K : Type) [Field K] [NumberField K] {H : ℕ} (hH : 0 < H) :
    Ideal.span ({(H : 𝓞 K)} : Set (𝓞 K)) ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast hH.ne')

def cubeOffset (a : ModRing K H) (y : Y) : ↥(cube e H) :=
  alignedSite e (aligned_modulus_ne K hH) a (cube_transversal e hH) y

theorem reduce_position (H : ℕ) (x : 𝓞 K) :
    reduceMod K H (position e H x) = reduceMod K H x := by
  have hz : reduceMod K H (H • address e H x) = 0 := by
    rw [nsmul_eq_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  rw [position,map_sub,hz,sub_zero]

theorem cubeOffset_shift (a : ModRing K H) (y : Y) (x : 𝓞 K) :
    cubeOffset e hH a (timedShift e x y) =
      ⟨position e H ((cubeOffset e hH a y).val + x),tile_position e hH _⟩ := by
  let m := Ideal.span ({(H : 𝓞 K)} : Set (𝓞 K))
  let E := cube_transversal e hH
  have h0 : reduceMod K H (cubeOffset e hH a y).val =
        readIdeal e m (aligned_modulus_ne K hH) y.2 - a :=
    E.apply_symm_apply _
  apply E.injective
  change E (E.symm (readIdeal e m (aligned_modulus_ne K hH) (timedShift e x y).2 - a)) = reduceMod K H (position e H ((cubeOffset e hH a y).val + x))
  rw [Equiv.apply_symm_apply,reduce_position,map_add,h0]
  simp only [timedShift,readIdeal_shiftState,reduceMod,m]
  abel

include hH in
theorem offset_address {M : ℝ} (hm : 0 ≤ M) (z : ↥(cube e H)) {x : 𝓞 K}
    (hx : x ∈ centredBox e (M * H)) : address e H (z.val + x) ∈ tiles e (M + 1) := by
  refine tile_address e hH (add_nonneg hm zero_le_one) ?_
  rw [mem_centredBox]
  intro i
  have hx' := (Nat.le_floor_iff (mul_nonneg hm (Nat.cast_nonneg H))).mp
    ((mem_centredBox e _ _).mp hx i)
  have hz := (mem_cube_coords e _ _).mp z.property i
  have hb : (e (z.val + x) i).natAbs ≤ H + (e x i).natAbs := by
    rw [map_add,Pi.add_apply]
    omega
  apply (Nat.le_floor_iff (by positivity : 0 ≤ (M + 1) * (H : ℝ))).mpr
  have hb' := (Nat.cast_le (α := ℝ)).mpr hb
  rw [Nat.cast_add] at hb'
  linarith

end SarnakK.OrdinaryLaw
