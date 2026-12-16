module

public import SarnakK.HeckeBridgeSupplyRate
public import SarnakK.HeckeBridgeWindow

/-!
# Uniform period, reciprocal mass and single-hit cutoffs for subwindows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

variable {A H : BallSupply K}

theorem sub_short {e : Coordinates K} {h : ℕ} {P Q : Finset (𝓞 K)}
    (hs : P ⊆ Q) (hb : ShortBand e h Q) : ShortBand e h P :=
  fun p => hb ⟨p.val,hs p.property⟩

omit [NumberField K] in
theorem sub_period {P P' Q Q' : Finset (𝓞 K)} (hp : P ⊆ P') (hq : Q ⊆ Q') :
    bandPeriod P' Q' ≤ bandPeriod P Q :=
  inf_le_inf (le_iInf fun p => iInf_le (principalRow P') ⟨p.val,hp p.property⟩)
    (le_iInf fun q => iInf_le (principalRow Q') ⟨q.val,hq q.property⟩)

theorem BallSupply.period_positive (A : BallSupply K) {i j : ℕ} (h : i ≠ j) :
    0 < Ideal.absNorm (bandPeriod (A.T (2^i)) (A.T (2^j))) := by
  let _ := A.single (2^i)
  let _ := A.single (2^j)
  rw [← period_card (fun p hp => (A.bounds _ p hp).1)
    (fun q hq => (A.bounds _ q hq).1) (A.inj _) (A.inj _) (A.different h)]
  exact Fintype.card_pos

theorem BallSupply.sub_period_bound (hr : H.r ≤ A.r) {i j : ℕ} (h : i ≠ j) :
    (Ideal.absNorm (bandPeriod (H.T (2^i)) (H.T (2^j))) : ℝ) ≤
      Ideal.absNorm (bandPeriod (A.T (2^i)) (A.T (2^j))) :=
  Nat.cast_le.mpr (Nat.le_of_dvd (A.period_positive h)
    (Ideal.absNorm_dvd_absNorm_of_le (sub_period (A.subball H hr _) (A.subball H hr _))))

theorem BallSupply.ControlledSupply.mass_rate {H : ℕ → BallSupply K}
    (h : BallSupply.ControlledSupply H) :
    ∃ a : ℕ → ℝ, (∀ m, 1 ≤ a m) ∧ RealTowerBound a ∧
      TowerEventually (fun m i => ∀ b : ℕ, i ≤ b → ((H m).T (2^i)).Nonempty ∧
        (realMass ((H m).T (2^i)))⁻¹ ≤ a m*((b:ℝ)+1)) := by
  obtain ⟨c,hc,hc',hlo⟩ := h.lower
  refine ⟨fun m => max 1 (c m)⁻¹,fun _ => le_max_left _ _,
    (RealTowerBound.const 1).maximum hc',hlo.mono ?_⟩
  intro m i hi b hb
  have hp := hc m
  refine ⟨hi.1,(inv_anti₀ (by positivity) hi.2).trans ?_⟩
  rw [inv_div,div_eq_mul_inv,mul_comm]
  exact mul_le_mul (le_max_right _ _) (add_le_add_left (Nat.cast_le.mpr hb) _) (by positivity)
    (le_trans zero_le_one (le_max_left _ _))

end SarnakK.Hecke
