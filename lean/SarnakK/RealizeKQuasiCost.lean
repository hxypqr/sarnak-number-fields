module

public import SarnakK.RealizeKThree
public import SarnakK.RealizeKSkewLog
public import SarnakK.PlaneKSandersFixed

/-!
# Quasipolynomial complexity for the order-three inverse theorem

The parameter is logarithmic in the reciprocal uniformity threshold.
Quasipolynomial Bogolyubov and binary symmetry tests keep the refined
rank polynomial in this parameter.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Quasi
open Cost (Small Single)
open scoped Classical

def signal (b : ℕ) := (2^b)^2
def rows (b : ℕ) := 8*b+2
def rank (b : ℕ) := 2^40*b^5 + rows b + 1
def tolerance (b : ℕ) := 4*(rank b)^2*signal b
def steps (b : ℕ) := 8*signal b^4*tolerance b
def wave (b : ℕ) := 16*3200^(6*rank b)
def radius (b : ℕ) := 16*rows b*steps b + 2*rows b*(8*wave b+1)*tolerance b
def inner (b : ℕ) := 64+32*signal b+8*9^(rank b)*radius b
def total (b : ℕ) := 4+rank b+(100*inner b)^(2*rank b)*(2*signal b)

theorem signal_pos (b : ℕ) : 0 < signal b := by unfold signal; positivity
theorem rows_pos (b : ℕ) : 0 < rows b := by unfold rows; positivity
theorem rank_pos (b : ℕ) : 0 < rank b := Nat.succ_pos _
theorem tolerance_pos (b : ℕ) : 0 < tolerance b := by
  have := signal_pos b
  have := rank_pos b
  unfold tolerance
  positivity
theorem steps_pos (b : ℕ) : 0 < steps b := by
  have := signal_pos b
  have := tolerance_pos b
  unfold steps
  positivity
theorem radius_pos (b : ℕ) : 0 < radius b := by
  have := rows_pos b
  have := steps_pos b
  unfold radius
  positivity
theorem inner_pos (b : ℕ) : 0 < inner b := by unfold inner; positivity

theorem rows_small : Small rows :=
  ((Small.const 8).mul Small.param).add (Small.const 2)
theorem rank_small : Small rank :=
  (((Small.const (2^40)).mul (Small.param.pow 5)).add rows_small).add (Small.const 1)
theorem signal_single : Single signal :=
  ((Small.const 2).single.pow Small.param).pow (Small.const 2)
theorem tolerance_single : Single tolerance :=
  ((Small.const 4).mul (rank_small.pow 2)).single.mul signal_single
theorem steps_single : Single steps :=
  ((Small.const 8).single.mul (signal_single.pow (Small.const 4))).mul tolerance_single

theorem wave_single : Single wave :=
  (Small.const 16).single.mul ((Small.const 3200).single.pow ((Small.const 6).mul rank_small))

theorem radius_single : Single radius := by
  have h := ((Small.const 16).mul rows_small).single.mul steps_single
  have k := ((Small.const 8).single.mul wave_single).add (Small.const 1).single
  exact h.add ((((Small.const 2).mul rows_small).single.mul k).mul tolerance_single)

theorem inner_single : Single inner := by
  have h := (Small.const 64).single.add ((Small.const 32).single.mul signal_single)
  have k := (Small.const 8).single.mul ((Small.const 9).single.pow rank_small)
  exact h.add (k.mul radius_single)

theorem total_single : Single total := by
  have h := ((Small.const 100).single.mul inner_single).pow ((Small.const 2).mul rank_small)
  exact ((Small.const 4).add rank_small).single.add
    (h.mul ((Small.const 2).single.mul signal_single))

theorem log_signal : ∃ C : ℕ, ∀ k : ℕ, Cost.signal (2^k) ≤ 2^((k+2)^C) := by
  obtain ⟨c,hc⟩ := Cost.signal_small
  have h : Small (fun k => (k+2)*c) :=
    (Small.param.add (Small.const 2)).mul (Small.const _)
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun k => (hc _).trans ?_⟩
  have hb : 2^k+2 ≤ 2^(k+2) := by
    rw [pow_add]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  refine (Nat.pow_le_pow_left hb c).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (hC _)

end SarnakK.Hecke.CoordinateInverse.Derivative.Quasi
