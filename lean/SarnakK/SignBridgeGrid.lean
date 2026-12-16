module

public import SarnakK.SignBridgeHorizontal

/-!
# Constancy of a bounded integer polynomial on a translated box
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open scoped BigOperators ComplexConjugate Classical

open MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- A bound of `2*B` leaves at most `4*B+1` integer values. -/
def radius (r : ℕ) (B : ℝ) : ℝ := (4*B+1)*r + 1

theorem radius_pos (r : ℕ) {B : ℝ} (hB : 0 ≤ B) : 0 < radius r B := by
  unfold radius
  positivity

theorem grid_constant_real {r : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {p : MvPolynomial ι ℤ} (hp : p.totalDegree ≤ r) (y : ι → ℝ)
    (hb : ∀ x : ι → ℝ, ‖x - y‖ ≤ radius r B →
      |eval₂Hom (Int.castRingHom ℝ) x p| ≤ 2*B) :
    ∃ c : ℤ, p = C c := by
  let b := ⌊2*B⌋₊
  let Y := Finset.Icc (-(b:ℤ)) (b:ℤ)
  let S (i : ι) := Finset.Icc ⌊y i⌋ (⌊y i⌋ + (Y.card*r : ℕ))
  have hy : (Y.card:ℝ) ≤ 4*B+1 := by
    have hY : Y.card = 2*b+1 := by unfold Y; rw [Int.card_Icc]; omega
    rw [hY]
    push_cast
    linarith only [show (b:ℝ) ≤ 2*B from Nat.floor_le (by positivity)]
  apply grid_constant (S := S) (Y := Y) hp
  · intro i
    dsimp [S]
    rw [Int.card_Icc ⌊y i⌋]
    omega
  intro x hx
  have ha : ‖(fun i => (x i:ℝ)) - y‖ ≤ radius r B := by
    apply (pi_norm_le_iff_of_nonneg (radius_pos r hB).le).mpr
    intro i
    change ‖(x i:ℝ) - y i‖ ≤ radius r B
    rw [Real.norm_eq_abs,abs_le]
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (hx i)
    have lo' : (⌊y i⌋:ℝ) ≤ x i := by exact_mod_cast lo
    have hi' : (x i:ℝ) ≤ ⌊y i⌋ + (Y.card:ℝ)*r := by exact_mod_cast hi
    unfold radius
    constructor
    · have h0 : 0 ≤ (4*B+1)*(r:ℝ) := by positivity
      linarith only [Int.lt_floor_add_one (y i),lo',h0]
    · linarith only [mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg r),
        Int.floor_le (y i),hi']
  have hh := hb _ ha
  rw [cast_eval] at hh
  have hg : (eval x p).natAbs ≤ b := by
    apply Nat.le_floor
    simpa using hh
  exact Finset.mem_Icc.mpr (by omega)

end SarnakK.Horizontal
