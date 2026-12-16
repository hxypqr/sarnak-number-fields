module

public import SarnakK.CharBridgePlaneSlice
public import SarnakK.MarkWaveMatrixInverse
public import SarnakK.MarkWaveMonomial

/-! # Uniform height, norm and denominator bounds for the selected coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Plane
open Module

variable {I J : Type} [Fintype I] [Fintype J]
variable {w : I → ℕ} {v : J → ℕ} {m l : ℕ} {A : Matrix I J ℚ}

def height (b : ℕ) := MarkWave.inverseCost (b+1)

def control (b : ℕ) := (b+1) * (height b).factorial

theorem control_tower (u : ℕ → ℕ) (hu : TowerBound u) :
    TowerBound (fun n => control (u n)) :=
  (hu.add (TowerBound.const 1)).mul
    (factorial_bound (inverseCost_tower (hu.add (TowerBound.const 1))))

theorem control_pos (b : ℕ) : 0 < control b := by unfold control; positivity

theorem le_control (b : ℕ) : b ≤ control b :=
  (Nat.le_succ b).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

theorem dot_size {b : ℕ} {x : I → ℝ} {r : ℝ} {a : I → ℚ}
    (hi : Fintype.card I ≤ b) (hn : ∀ i, (a i).num.natAbs ≤ height b)
    (hr : 0 ≤ r) (hx : ∀ i, |x i| ≤ r) :
    |∑ i, (a i:ℝ)*x i| ≤ control b * r := by
  have h (i : I) : |(a i:ℝ)*x i| ≤ height b * r := by
    rw [abs_mul]
    have ha : |(a i:ℝ)| ≤ height b := by
      rw [← Real.norm_eq_abs]
      exact rational_size (hn i)
    exact mul_le_mul ha (hx i) (abs_nonneg _) (Nat.cast_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => h i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.mul_le_mul (hi.trans (Nat.le_succ b)) (Nat.self_le_factorial _))) hr

theorem dot_denom {b q : ℕ} {x : I → ℝ} {a : I → ℚ}
    (hd : ∀ i, (a i).den ≤ height b) (hx : ∀ i, Denom q (x i)) :
    Denom (control b*q) (∑ i, (a i:ℝ)*x i) := by
  have h (i : I) : Denom (control b*q) ((a i:ℝ)*x i) := by
    obtain ⟨n,hn⟩ := hx i
    have hdiv : (a i).den ∣ control b :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial (a i).den_pos (hd i)) _
    obtain ⟨k,hk⟩ := hdiv
    refine ⟨(a i).num*k*n,?_⟩
    have hp : (0:ℝ) < (a i).den := by exact_mod_cast (a i).den_pos
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,← hn,hk,Nat.cast_mul,Nat.cast_mul,
      Rat.cast_def]
    field_simp
  choose n hn using h
  refine ⟨∑ i, n i,?_⟩
  rw [Finset.mul_sum,Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => hn i

end Plane
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport