module

public import SarnakK.RaisingBridgeCenterSystem
public import SarnakK.RaisingBridgeVerticalReduction

/-!
# Effective central directions and the vertical reduction

The height of a second integral central direction is polynomial in the
input height for fixed dimension and degree. The same exponent works
for every group and every designated final axis.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open Hecke
variable {A : BallSupply K} {P : Finset (𝓞 K)} {a b B J i u H D R : ℕ}
    {L X β c : ℝ} {e : Coordinates K}


open CentralDirections KernelGrowth

theorem center_lift (r s : ℕ) : CenterLift r s := by
  let d := rowOrder (r+1) s * SmallKernel.exponent (r+1) * (PowerFlow.liftPower s ^ (r+1)) + 2
  refine ⟨d,Nat.le_add_left _ _,?_⟩
  filter_upwards [VerticalChart.ready r s, eventually_ge_atTop (r+1),
    eventually_ge_atTop (kernelOrder s),
    eventually_ge_atTop (integer_height (Fin (r+1)) (kernelOrder s)).choose]
    with D ht hd hk hc
  intro p M hr hM j hj hn
  have h : Good M s D := ⟨hM,ht.two,ht.degree,by rw [hr]; exact ht.card⟩
  obtain ⟨A,ha,hA⟩ := integer_matrix h hk (by rw [hr]; exact hc)
  have hs : CentralDirections.System M A := hA
  let B := D^rowOrder p.dim s
  have hb : D ≤ B := Nat.le_self_pow (by unfold rowOrder; omega) _
  obtain ⟨z,hz,hz',he⟩ := hs.small_vector hM hj hn (ht.two.trans hb)
    ((show p.dim ≤ D by omega).trans hb) ha
  let T := B^SmallKernel.exponent p.dim
  have hT : D ≤ T := hb.trans (Nat.le_self_pow (SmallKernel.exponent_pos _).ne' _)
  have hg : Good M s T :=
    ⟨hM.mono le_rfl hT,ht.two.trans hT,ht.degree.trans hT,h.card.trans hT⟩
  obtain ⟨x,hx,hi,hsize,hne⟩ := hs.lift hg (ht.interpolation.trans hT) hz hz' he
  refine ⟨x,hx,hi,hsize.trans ?_,hne⟩
  have hle : T^(PowerFlow.liftPower s ^ p.dim) ≤ D^d := by
    unfold T B
    rw [← pow_mul,← pow_mul,hr,←mul_assoc]
    exact Nat.pow_le_pow_right (le_trans (by decide : 1 ≤ 2) ht.two) (Nat.le_add_right _ _)
  exact_mod_cast hle

theorem VerticalReduction.noHorizontal (h : VerticalReduction A e a b) (hA : ThinBall A)
    (ha : 0 < a) (hb : 1 < b) : NoHorizontalReduction A e a b :=
  h.of_centers hA ha hb center_lift

theorem top_cells_of_vertical {T : Finset Letter} (ht : IntegralLetters T)
    (d : Grades) (hA : ThinBall A)
    (h : ∀ a : ℕ, 0 < a → ∃ b : ℕ, 1 < b ∧ VerticalReduction A e a b ∧
      ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J → ∀ L : ℝ, 1 < L → ∀ R : ℕ, ArchInput A a b B J L R) :
    TowerTopCells A e (weightedWaves e T d) := by
  refine top_cells_of_no_horizontal ht d hA ?_
  intro a ha
  obtain ⟨b,hb,hred,harch⟩ := h a ha
  exact ⟨b,hb,hred.noHorizontal hA ha hb,harch⟩

end SarnakK.PrimeTransfer
