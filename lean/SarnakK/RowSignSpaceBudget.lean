module

public import SarnakK.RowSignScales
public import SarnakK.RowSignTravel

/-!
# Marked windows simultaneously supply the spectral and counting budgets
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open PrimeTransfer PrimeTransfer.ArchPeriod PrimeTransfer.MarkGraph Hecke Filter
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
variable {a b B J i u H v D w p : ℕ} {X Y α γ : ℝ}

structure SpaceBudget (e : Coordinates K) (A : BallSupply K) (d u H D p w : ℕ)
    (X α γ : ℝ) : Prop where
  positive : 0 < X
  scale : 1 ≤ Real.log X
  side : 0 < H
  primes : (D:ℝ)^p ≤ ((2^u:ℕ):ℝ)
  outer : ((2^u:ℕ):ℝ) ≤ X
  room : ((2^u:ℕ):ℝ)^20 ≤ H
  count : demand D p w X ≤ (A.T (2^u)).card
  volume : demand D p w X ≤ (X/(H:ℝ))^dK
  bound : (1/(α*(X/(H:ℝ))^dK))*(2*(2*primeError (2^u))^2)*(γ*(X/(H:ℝ))^dK) ≤
    (demand D p w X)⁻¹
  growth : ∀ j : Fin d, Growth (allPull e d j) (A.T (2^u)) (j.val+1) (((2^u:ℕ):ℝ)^(d+1))

set_option maxHeartbeats 1800000 in
theorem space_budget (e : Coordinates K) (A : BallSupply K) (d a b B J w v : ℕ)
    (hb : (4*w+1)*20 ≤ b) (hv : 0 < v) (ha : 0 < α) (hg : 0 < γ) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D p : ℕ}, MarkedWindow a b B J i u H X →
      1 ≤ D → D^p ≤ 2^i → SpaceBudget e A d u (v*H) D p w X α γ := by
  have hu := window_late a b B J (by omega : 1 < b)
    (Eventually.of_forall (fun _ : ℕ => True.intro)) ((prime_square A).and (dyadic_growth e d))
  filter_upwards [hu,log_volume J w hv,log_room 1 B,eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (64*γ/α))]
    with X hc hy hout hX hx hconst
  intro i u H D p hw hD hpow
  have hl := one_le_two.trans hx
  have hlog : 0 < Real.log X := zero_lt_one.trans_le hl
  have hH : 0 < H := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hw.side_lower)
  have hh : 0 < v*H := by positivity
  have hvol := hy H hH hw.side_upper
  have hd := demand_log hx hw hpow w
  have hs := Nat.pow_le_pow_right (by decide : 0 < 2) (hw.separated (by omega) (by linarith)).le
  obtain ⟨hcard,hgrowth⟩ := (hc hw).2
  refine ⟨hX,hl,hh,by exact_mod_cast hpow.trans hs,?_,?_,?_,?_,?_,
    hgrowth A _ (Finset.Subset.refl _)⟩
  · push_cast
    simpa only [one_le_div (show 0 < (2:ℝ)^u by positivity)] using
      hout _ (by positivity) hw.large_upper
  · push_cast
    exact hw.side_lower.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hv))
  · apply le_of_sq_le_sq _ (by positivity)
    have hd' : 0 ≤ demand D p w X := by unfold demand; positivity
    refine (pow_le_pow_left₀ hd' hd 2).trans ?_
    rw [← pow_mul]
    exact ((pow_le_pow_right₀ hl (by omega)).trans hw.large_lower).trans hcard
  · exact (hd.trans hvol).trans (le_self_pow₀ ((one_le_pow₀ hl).trans hvol)
      (Module.finrank_pos (R := ℚ) (M := K)).ne')
  exact demand_error (by unfold demand; positivity) hl hd hb hw ha hg (by positivity) hconst

end SarnakK.SimLift
