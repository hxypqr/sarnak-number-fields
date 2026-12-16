module

public import SarnakK.MarkWaveCommonCoeff
public import SarnakK.MarkWaveNet
public import SarnakK.MatrixHeight

/-!
# Rational determinant and inverse bounds with variable dimension
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open Hecke Matrix
open scoped Classical BigOperators

variable {I J : Type} {b : ℕ}

def MatrixSize (b : ℕ) (A : Matrix I J ℚ) : Prop :=
  ∀ i j, (A i j).num.natAbs ≤ b ∧ (A i j).den ≤ b

def inverseCost (b : ℕ) := b.factorial * (b.factorial*(b+1))^b

theorem inverseCost_tower {b : ℕ → ℕ} (hb : TowerBound b) :
    TowerBound (fun n => inverseCost (b n)) := by
  have h := factorial_bound hb
  exact h.mul (variable_power (h.mul (hb.add (TowerBound.const 1))) hb)

theorem inverseCost_pos (b : ℕ) : 0 < inverseCost b :=
  Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)) _)

theorem ScaledCoeff.ratio {D A : ℕ} {x y : ℚ} (h : ScaledCoeff D A x)
    (g : ScaledCoeff D A y) (hd : 0 < D) (hy : y ≠ 0) :
    (x/y).num.natAbs ≤ A ∧ (x/y).den ≤ A := by
  obtain ⟨a,ha,h₁⟩ := h
  obtain ⟨c,hc,h₂⟩ := g
  have hc' : c ≠ 0 := by
    intro h₀
    exact (mul_ne_zero (by positivity : (D:ℚ) ≠ 0) hy) (hc.trans (by rw [h₀,Int.cast_zero]))
  have he : x / y = Rat.divInt a c := by
    rw [Rat.divInt_eq_div,← ha,← hc,mul_div_mul_left _ _ (by positivity : (D:ℚ) ≠ 0)]
  rw [he]
  constructor
  · by_cases hz : a = 0
    · simp [hz]
    exact (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd _ hc') hz).trans h₁
  simpa only [Int.natAbs_natCast] using
    (Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a c) hc').trans h₂

namespace MatrixSize

variable [Fintype I] [DecidableEq I] {A : Matrix I I ℚ}

theorem determinant (h : MatrixSize b A) (hi : Fintype.card I ≤ b) :
    ScaledCoeff (b.factorial ^ Fintype.card I) (inverseCost b) A.det := by
  let H := b.factorial*(b+1)
  have hH : 1 ≤ H := Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)
  choose z hz ha using fun i j => ScaledCoeff.of_size (h i j).1 (h i j).2
  let Z : Matrix I I ℤ := Matrix.of z
  have he : (Int.castRingHom ℚ).mapMatrix Z = (b.factorial:ℚ) • A := by
    ext i j
    exact (hz i j).symm
  refine ⟨Z.det,?_,?_⟩
  · rw [Nat.cast_pow,← Matrix.det_smul,← he,← RingHom.map_det]
    rfl
  have hh : |(Z.det:ℝ)| ≤ ((Fintype.card I).factorial : ℝ) * (H:ℝ)^Fintype.card I := by
    apply ColourMatrix.det_bound Z (by exact_mod_cast hH)
    intro i j
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast ha i j
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hh
  refine le_trans ?_ (Nat.mul_le_mul (Nat.factorial_le hi) (Nat.pow_le_pow_right hH hi))
  exact_mod_cast hh

theorem inverse (h : MatrixSize b A) (hi : Fintype.card I ≤ b) (ha : A.det ≠ 0) :
    MatrixSize (inverseCost b) A⁻¹ := by
  intro i j
  have hb := (A i j).den_pos.trans_le (h i j).2
  have hc : MatrixSize b (A.updateRow j (Pi.single i 1)) := by
    intro x y
    by_cases hx : x = j
    · subst x
      rw [Matrix.updateRow_self,Pi.single_apply]
      split <;> simp <;> exact hb
    rw [Matrix.updateRow_ne hx]
    exact h x y
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,
    ← div_eq_inv_mul,Matrix.adjugate_apply]
  exact (hc.determinant hi).ratio (h.determinant hi) (pow_pos (Nat.factorial_pos _) _) ha

end MatrixSize
end SarnakK.PrimeTransfer.MarkWave
