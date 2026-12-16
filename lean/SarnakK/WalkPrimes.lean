module

public import SarnakK.HeckeBridgeSize
public import SarnakK.CharBridgeStripRoom
public import SarnakK.RowSignClean

/-!
# A uniform lower bound on the number of available prime labels
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open Filter NumberField PrimeTransfer Hecke ColourMatrix OrbitOrders
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


theorem prime_square (A : BallSupply K) :
    ∀ᶠ u : ℕ in atTop, (2:ℝ)^u ≤ ((A.T (2^u)).card:ℝ)^2 := by
  obtain ⟨c,hc,ha⟩ := A.dyadic_lower
  filter_upwards [ha,A.cell_card_growth hc ((c*(3/4))⁻¹) 1] with u hu hb
  have ht : A.Cell u A.r c (A.T (2^u)) :=
    ⟨Finset.Subset.refl _,hu.1,hu.2,1,Metric.mem_ball_self A.pos,
      fun p hp => ((A.full _ _).mp hp).2.2⟩
  have h₁ := hb _ _ ht
  rw [pow_one,inv_mul_le_iff₀ (by positivity)] at h₁
  have hd : 0 < dK := Module.finrank_pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < c*(3/4))
  calc
    _ ≤ c*(3/4) * ((2:ℝ)^dK)^u :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
        (le_self_pow₀ (by norm_num) hd.ne') _) (by positivity)
    _ ≤ _ := ht.card_lower
    _ ≤ (↑(A.T (2^u)).card:ℝ)*(c*(3/4)*(A.T (2^u)).card) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

theorem window_labels (A : BallSupply K) (a b B J : ℕ) (hb : 32 ≤ b) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
      (Real.log X)^16 ≤ ((A.T (2^u)).card:ℝ) := by
  filter_upwards [window_late a b B J (by omega : 1 < b)
    (Eventually.of_forall (fun _ : ℕ => True.intro)) (prime_square A),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hx hl
  intro i u H h
  have hs : ((Real.log X)^16)^2 ≤ ((A.T (2^u)).card:ℝ)^2 := by
    rw [← pow_mul]
    exact ((pow_le_pow_right₀ hl hb).trans h.large_lower).trans (hx h).2
  exact le_of_sq_le_sq hs (by positivity)

end SarnakK.SimLift
