module

public import SarnakK.RaisingBridgeTowerBase
public import SarnakK.RaisingBridgeShort

/-!
# One directional approximation input for both types of lift

The base side is short relative to the prime radius. Later levels
may have any fixed number of additional prime factors. Taking zero
such factors and the full cell recovers the input for length jumps.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

def CellCutApproximation (A : BallSupply K) (e : Coordinates K)
    (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ (k j : ℕ), 2*dK ≤ k → ∀ c t : ℝ, 0 < c → 0 < t →
    ∀ᶠ i : ℕ in atTop, ∀ {P : Finset (𝓞 K)} {ξ : ℝ} {h : ℕ},
      A.Cell i ξ c P → (∃ m : ℕ, h = 2^m) → (i+1)^7 ≤ h → h ≤ (i+1)^19 →
      CutApproximation e S k k P (towerSide i h (j+1)) t

theorem short_of_cells {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
    (hc : ∀ A : BallSupply K, CellCutApproximation A e S) : ShortCutApproximation e S := by
  intro H k hk t ht
  obtain ⟨c,hc',hl⟩ := H.dyadic_lower
  filter_upwards [hl,hc H k 0 hk c t hc' ht] with i hi hs
  intro h hpow hh hu
  have hcell : H.Cell i H.r c (H.T (2^i)) :=
    ⟨Finset.Subset.refl _,hi.1,hi.2,1,Metric.mem_ball_self H.pos,
      fun p hp => Metric.mem_ball.mp ((H.full _ p).mp hp).2.2⟩
  simpa only [towerSide,zero_add,pow_one] using hs hcell hpow hh hu

variable {i h : ℕ} {Y : ℝ} (s : ShortScale K i h Y)

theorem ShortScale.side_positive (s : ShortScale K i h Y) : 0 < h :=
  lt_of_lt_of_le (by positivity) s.lower

include s in
theorem ShortScale.tower_dyadic (j : ℕ) : ∃ m : ℕ, towerSide i h j = 2^m := by
  obtain ⟨m,rfl⟩ := s.dyadic
  exact ⟨i*j+m,by rw [towerSide,pow_add,pow_mul]⟩

include s in
theorem ShortScale.tower_lower (j : ℕ) : ((i:ℝ)+1)^7 ≤ towerSide i h j := by
  have hh : (i+1)^7 ≤ towerSide i h j := s.lower.trans (Nat.le_mul_of_pos_left _ (by positivity))
  exact_mod_cast hh

include s in
theorem ShortScale.tower_log (j : ℕ) :
    Real.log (towerSide i h j) ≤ ((j:ℝ)+1)*((i:ℝ)+1) := by
  have hh := s.side_positive
  have ht := s.log
  have h₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [towerSide,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,add_mul]
  have h₁ := (mul_le_of_le_one_right (Nat.cast_nonneg i) h₂).trans
    (le_add_of_nonneg_right zero_le_one)
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)) ht

end SarnakK.PrimeTransfer
