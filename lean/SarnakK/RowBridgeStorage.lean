module

public import SarnakK.RowBridgeOffsets

/-!
# Storing a dilated window by one offset and one record per intersected tile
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

variable {J : Type} (a : ModRing K H) (d : 𝓞 K) (M : ℝ)

abbrev WindowCode (e : Coordinates K) (H : ℕ) (M : ℝ) (J : Type) :=
  ↥(cube e H) × (↥(tiles e (M + 1)) → J)

def windowPick (pick : Y → J) (y : Y) : WindowCode e H M J :=
  let z := cubeOffset e hH a y
  (z,fun i => pick (timedShift e (H • i.val - z.val) y))

def windowWord (f : J → ↥(cube e H) → ℝ) (j : WindowCode e H M J) (x : 𝓞 K) : ℝ :=
  let u := j.1.val + d * x
  if h : address e H u ∈ tiles e (M + 1) then
    f (j.2 ⟨address e H u,h⟩) ⟨position e H u,tile_position e hH u⟩
  else 0

theorem windowWord_bound {f : J → ↥(cube e H) → ℝ} (hf : ∀ j x, |f j x| ≤ 1)
    (j : WindowCode e H M J) (x : 𝓞 K) : |windowWord e hH d M f j x| ≤ 1 := by
  unfold windowWord
  dsimp only
  split
  · exact hf _ _
  · simp

theorem windowWord_shift {M : ℝ} (hm : 0 ≤ M) (f : J → ↥(cube e H) → ℝ)
    (pick : Y → J) (y : Y) {x : 𝓞 K} (hx : d * x ∈ centredBox e (M * H)) :
    windowWord e hH d M f (windowPick e hH a M pick y) x =
      alignWord e (aligned_modulus_ne K hH) a Subtype.val (cube_transversal e hH)
        (fun z => f (pick z)) (timedShift e (d * x) y) := by
  let z := cubeOffset e hH a y
  let u := z.val + d*x
  have ha := offset_address e hH hm z hx
  have he : timedShift e (-(position e H u)) (timedShift e (d * x) y) =
      timedShift e (H • address e H u - z.val) y := by
    have ht : -(position e H u) + d*x = H • address e H u - z.val := by
      unfold position
      dsimp only [u]
      abel
    refine Prod.ext rfl ?_
    change shiftState e (-(position e H u)) (shiftState e (d * x) y.2) =
      shiftState e (H • address e H u - z.val) y.2
    rw [← shiftState_add,ht]
  change windowWord e hH d M f (z,fun i => pick (timedShift e (H • i.val - z.val) y)) x =
    f (pick (timedShift e (-(cubeOffset e hH a (timedShift e (d * x) y)).val)
      (timedShift e (d * x) y))) (cubeOffset e hH a (timedShift e (d * x) y))
  rw [cubeOffset_shift]
  change (if h : address e H u ∈ tiles e (M + 1) then
      f (pick (timedShift e (H • address e H u - z.val) y))
        ⟨position e H u,tile_position e hH _⟩ else 0) =
    f (pick (timedShift e (-(position e H u)) (timedShift e (d * x) y)))
      ⟨position e H u,tile_position e hH _⟩
  rw [dite_eq_left ha,he]

include hH in
theorem windowCode_cost [Fintype J] [Nonempty J] :
    Real.log (Fintype.card (WindowCode e H M J)) =
      Real.log ((cube e H).card : ℝ) +
        (tiles e (M + 1)).card * Real.log (Fintype.card J) := by
  have h : 0 < (cube e H).card := by rw [card_cube]; positivity
  unfold WindowCode
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,
    Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]

end SarnakK.OrdinaryLaw
