module

public import SarnakK.PrefixBridgeRetained

/-!
# The two terminal slices with a common loss

The lower slice uses the centered box and the upper one uses the
dyadic cube. The two choices have the same price, a constant that
does not depend on the history, the suffix or the seed size.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter NumberField MeasureTheory Metric Hecke PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {P : BallSupply K}
local notation "dK" => Module.finrank ℚ K

def prefixOuter (e : Coordinates K) : ℝ := max 3 (prefixPadding e : ℝ)

theorem prefixOuter_pos (e : Coordinates K) : 0 < prefixOuter e :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

structure PrefixSizing (e : Coordinates K) (B C T r₀ W J : ℝ) : Prop where
  balance : 0 < C
  time : 0 < T
  width : 4 ≤ W
  factor : 1 ≤ J
  radius : 2 * C * B * prefixOuter e * J ≤ r₀

def prefixSliceLoss (e : Coordinates K) (B C r₀ : ℝ) : ℝ :=
  prefixTimeCost dK B r₀ * prefixSiteCost dK C (prefixOuter e)

variable (L : UpperBox e Ω R U P) {A : EntropyState e R U}
    {C T r₀ W Y J : ℝ} (Z : PrefixSizing e L.B C T r₀ W J) {k N q n : ℕ}

local notation "D" => prefixOuter e
local notation "X" => prefixSites dK C D W

theorem prefixSiteCost_nonneg (hC : 0 < C) :
    0 ≤ prefixSiteCost dK C (prefixOuter e) := by
  have := prefixOuter_pos e
  unfold prefixSiteCost prefixMargin
  positivity

include Z in
theorem PrefixSizing.nonneg : 0 ≤ prefixSliceLoss e L.B C r₀ := by
  have hc := Z.balance
  have hd := prefixOuter_pos e
  have hj := Z.factor
  have hb := L.pos
  have hr : 0 < r₀ := lt_of_lt_of_le (by positivity) Z.radius
  exact mul_nonneg (by unfold prefixTimeCost; positivity) (prefixSiteCost_nonneg hc)

include Z in
set_option maxHeartbeats 1300000 in
theorem PrefixSizing.lower_slice (hR : Tendsto R (U : Filter ℕ) atTop)
    (F : PrefixWindow e A.toEntropyWindow C T r₀ W Y)
    (hy : 0 < Y) (hk : 0 < k)
    (hK : (k : ℝ)^dK ∈ Set.Icc (3/4*T^dK*Y) (J*(3/4*T^dK*Y)))
    (hq : (q : ℝ)^dK ∈ Set.Icc (X*Y) (2^dK * (X*Y))) :
    ∃ G : EntropySlice A (prefixSliceLoss e L.B C r₀),
      G.inner = L.prefixWindow hR (Nat.mul_pos (prefixPadding_pos e) hk)
        (prefix_centre_nonempty e ((prefixPadding e : ℝ)*q)) := by
  have ht := Z.time
  have hj := Z.factor
  have hd : (prefixPadding e : ℝ) ≤ D := le_max_right _ _
  have hd' := prefixOuter_pos e
  have hu : 1 ≤ (prefixPadding e : ℝ) := by exact_mod_cast prefixPadding_pos e
  have hl : 3/4*T^dK*Y ≤ ((prefixPadding e*k : ℕ) : ℝ)^dK := by
    rw [Nat.cast_mul,mul_pow]
    exact hK.1.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu))
  have hh : ((prefixPadding e*k : ℕ) : ℝ)^dK ≤ D^dK * (J * (T^dK*Y)) := by
    rw [Nat.cast_mul,mul_pow]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) hd _)
      (hK.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (by norm_num)) hy.le
  have S := PrefixWindow.subwindow L F hR ht Z.width Z.balance (prefixOuter_pos e)
    hj Z.radius le_rfl (by linarith) (Nat.mul_pos (prefixPadding_pos e) hk) hl hh
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg q)) hq.2
  exact ⟨L.prefixLowerSlice A hR hk hq.1 S.region S.sites
    (prefixSiteCost_nonneg Z.balance) S.mass S.count,rfl⟩

include Z in
set_option maxHeartbeats 1800000 in
theorem PrefixSizing.upper_slice (hR : Tendsto R (U : Filter ℕ) atTop)
    {z : ℝ} (F : PrefixWindow e A.toEntropyWindow C T r₀ W (Y*z))
    (hy : 0 < Y) (hk : 0 < k) (hN : 0 < N)
    (hz : (N : ℝ)^dK ≤ z ∧ z ≤ 4/3 * (N : ℝ)^dK)
    (hK : (k : ℝ)^dK ∈ Set.Icc (3/4*T^dK*Y) (J*(3/4*T^dK*Y)))
    (hn : ((2^n : ℕ) : ℝ)^dK ∈ Set.Icc ((N : ℝ)^dK * (X*Y)) (2^dK * ((N : ℝ)^dK * (X*Y)))) :
    ∃ G : EntropySlice A (prefixSliceLoss e L.B C r₀),
      G.inner = L.prefixWindow hR (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) hN) hk)
        (s := cube e (2^n)) (by rw [← Finset.card_pos,card_cube]; positivity) := by
  have ht := Z.time
  have hj := Z.factor
  have hd : (3 : ℝ) ≤ D := le_max_left _ _
  have hl : 3/4*T^dK*((N : ℝ)^dK*Y) ≤ ((3*N*k : ℕ) : ℝ)^dK := by
    push_cast
    rw [mul_pow,mul_pow,mul_assoc (3^dK : ℝ)]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)))
    exact (show 3/4*T^dK*((N : ℝ)^dK*Y) = (N : ℝ)^dK*(3/4*T^dK*Y) by ring).le.trans
      (mul_le_mul_of_nonneg_left hK.1 (by positivity))
  have hh : ((3*N*k : ℕ) : ℝ)^dK ≤ D^dK * (J * (T^dK*((N : ℝ)^dK*Y))) := by
    push_cast
    rw [mul_pow,mul_pow,mul_assoc]
    refine mul_le_mul (pow_le_pow_left₀ (by norm_num) hd _) ?_ (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_left hK.2 (by positivity : 0 ≤ (N : ℝ)^dK)).trans ?_
    linarith only [show 0 ≤ J*T^dK*(N : ℝ)^dK*Y by positivity]
  have h₁ : (N : ℝ)^dK*Y ≤ Y*z := (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hz.1 hy.le)
  have h₂ : Y*z ≤ 2*((N : ℝ)^dK*Y) := by
    linarith only [mul_le_mul_of_nonneg_left hz.2 hy.le,show 0 ≤ (N : ℝ)^dK*Y by positivity]
  have he : X * ((N : ℝ)^dK * Y) = (N : ℝ)^dK * (X*Y) := by ring
  have S := PrefixWindow.subwindow L F hR ht Z.width Z.balance (prefixOuter_pos e)
    hj Z.radius h₁ h₂ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) hN) hk) hl hh
    (le_mul_of_one_le_left (Nat.cast_nonneg (2^n : ℕ)) (show 1 ≤ D by linarith)) (by rw [he]; exact hn.2)
  rw [he] at S
  exact ⟨L.prefixUpperSlice A hR hN hk (by positivity) hn.1 S.region S.sites
    (prefixSiteCost_nonneg Z.balance) S.mass S.count,rfl⟩

end SarnakK.OrdinaryLaw
