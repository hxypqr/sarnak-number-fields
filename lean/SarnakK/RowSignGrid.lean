module

public import SarnakK.RowSignCompare

/-!
# Grid rigidity on an arbitrary translated coordinate window
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

def gridWidth (d : ℕ) (B : ℝ) : ℝ := (2 * (⌈B⌉₊:ℝ) + 1) * d + 1

theorem gridWidth_pos (d : ℕ) (B : ℝ) : 0 < gridWidth d B := by
  unfold gridWidth
  positivity

set_option maxHeartbeats 800000 in
theorem integral_constant {ι : Type} [Fintype ι] {P : MvPolynomial ι ℤ} {d : ℕ}
    (hd : P.totalDegree ≤ d) {B : ℝ} (z : ι → ℝ)
    (h : ∀ x, ‖x - z‖ ≤ gridWidth d B → |intEval P x| ≤ B) :
    ∃ c : ℤ, P = C c := by
  let b : ℕ := ⌈B⌉₊
  let N := (2*b+1)*d
  let S (i : ι) := Finset.Icc ⌊z i⌋ (⌊z i⌋ + (N:ℤ))
  let Y := Finset.Icc (-(b:ℤ)) (b:ℤ)
  have hc : Y.card = 2*b+1 := by
    rw [show Y = _ from rfl,Int.card_Icc]
    omega
  refine Horizontal.grid_constant (S := S) (Y := Y) hd ?_ ?_
  · intro i
    unfold S
    rw [hc,Int.card_Icc]
    unfold N
    omega
  intro x hx
  have hx' : ‖(fun i => (x i:ℝ)) - z‖ ≤ gridWidth d B := by
    have he : gridWidth d B = (N:ℝ)+1 := by unfold gridWidth N b; push_cast; rfl
    refine (pi_norm_le_iff_of_nonneg (gridWidth_pos d B).le).mpr fun i => ?_
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (hx i)
    have ht : (x i:ℝ) ≤ (⌊z i⌋:ℝ) + (N:ℝ) := by exact_mod_cast hu
    have ht' : (⌊z i⌋:ℝ) ≤ (x i:ℝ) := by exact_mod_cast hl
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le,he]
    constructor <;> linarith [Int.floor_le (z i),Int.lt_floor_add_one (z i),Nat.cast_nonneg (α := ℝ) N]
  have hb : |intEval P (fun i => (x i:ℝ))| ≤ (b:ℝ) := (h _ hx').trans (Nat.le_ceil _)
  rw [intEval,Horizontal.cast_eval,abs_le] at hb
  exact Finset.mem_Icc.mpr (by exact_mod_cast hb)

theorem window_constant (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0)
    {d : ℕ} {P : Poly} (hd : P.totalDegree ≤ d) {B H : ℝ} (z : V)
    (hH : ‖timeMul e a‖ * gridWidth d B ≤ H)
    (h : ∀ x, ‖timeMul e a x - z‖ ≤ H → |intEval P x| ≤ B) :
    ∃ c : ℤ, P = C c := by
  obtain ⟨y,rfl⟩ := (timeMulEquiv e ha).surjective z
  refine integral_constant hd (B := B) y fun x hx => h x ?_
  rw [timeMulEquiv_apply,← map_sub]
  exact ((timeMul e a).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans hH)

end SarnakK.SimLift
