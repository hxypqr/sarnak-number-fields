module

public import SarnakK.CharBridgeRecSupply
public import SarnakK.CharBridgeRecRecover
public import SarnakK.MarkWaveNet

/-! # The denominator and grid error fit the iteration budgets -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

variable {s j T W q Q U i h : ℕ}

def common (K : Type) [Field K] [NumberField K] (c C s U : ℕ) :=
  2^(Module.finrank ℚ K) * 2^s * multiplicity K c C s U

def start (s Q U : ℕ) := max (cost Q) (6 * Q.factorial * 2^s * U * U)

def allowance (e : Coordinates K) (s Q U : ℕ) :=
  max (denominator s Q U) (budget e s s Q U U)

theorem tower_sizes {u : ℕ → ℕ} (hu : TowerBound u) (e : Coordinates K) (c C s : ℕ) :
    TowerBound (fun n => start s (common K c C s (u n)) (u n)) ∧
    TowerBound (fun n => allowance e s (common K c C s (u n)) (u n)) := by
  have hQ : TowerBound (fun n => common K c C s (u n)) :=
    (TowerBound.const _).mul ((((TowerBound.const _).mul hu).pow _).mul (TowerBound.const _))
  have hF := factorial_bound hQ
  have hV : TowerBound (fun n => cost (common K c C s (u n))) :=
    ((TowerBound.const _).mul hQ).mul hF
  refine ⟨hV.maximum ((((TowerBound.const _).mul hF).mul (TowerBound.const _)).mul hu |>.mul hu),
    ?_⟩
  exact (((hF.pow _).mul hu).mul (TowerBound.const _)).maximum
    ((TowerBound.const _).mul (((hV.pow _).mul
      ((TowerBound.const _).mul (hu.mul hu))).mul (TowerBound.const _)))

theorem valid_sizes (hQ : 0 < Q) (hq : q ≤ U) (hW : W ≤ U)
    (hj : 0 < j) (hs : j ≤ s) (hr : SideRange i h) (hi : start s Q U ≤ i) :
    cost Q ≤ 2^i ∧ 6 * Q.factorial * 2^j * q * W < h^j ∧
      denominator j Q q ≤ allowance e s Q U ∧ budget e s j Q q W ≤ allowance e s Q U := by
  have ha : (i+1)^7 ≤ h := by
    rcases hr.2 with h|h
    · exact h.1
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^i)).trans h
  have hb := Nat.le_self_pow (by decide : 7 ≠ 0) (i+1)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi
  refine ⟨h₁.trans Nat.lt_two_pow_self.le,?_,?_,?_⟩
  · refine lt_of_le_of_lt ?_ (lt_of_le_of_lt h₂ ((lt_of_lt_of_le
      (Nat.lt_succ_self i) (hb.trans ha)).trans_le (Nat.le_self_pow hj.ne' h)))
    gcongr
  · refine le_trans ?_ (le_max_left _ _)
    unfold denominator
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.factorial_pos _) hs) hq)
      (Nat.factorial_le hs)
  refine le_trans ?_ (le_max_right _ _)
  have hd : 0 < dK := Module.finrank_pos
  have hp : 0 < sampleHeight e s := by unfold sampleHeight; positivity
  have hc := hQ.trans_le cost_ge
  unfold budget
  gcongr

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport