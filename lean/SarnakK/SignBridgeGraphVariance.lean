module

public import SarnakK.RaisingBridgeTileNoise

/-!
# Laplace and clipping parameters for polynomial complexity in the height
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Ordered

theorem height_entropy {D i m : ℕ} (hd : 2 ≤ D) (hi : i+1 ≤ D)
    {U : Type} [Fintype U] (hc : Fintype.card U ≤ (2^i)^(D^m)) :
    Real.log (2*(Fintype.card (U × U):ℝ)) ≤ 3*((D:ℝ)^(m+7))^2 := by
  have hd' : 1 ≤ D := by omega
  have h₁ : D ≤ D^(m+1) := le_self_pow₀ hd' (by omega)
  have h₂ : D^m ≤ D^(m+1) := Nat.pow_le_pow_right hd' (by omega)
  have h₃ := tile_entropy h₂ (hc.trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) ((Nat.le_of_succ_le hi).trans h₁)) _))
  refine h₃.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by norm_num))
  have h₄ : D^(m+1)+1 ≤ D^(m+7) := by
    refine le_trans ?_ (Nat.pow_le_pow_right hd' (by omega : m+1+1 ≤ m+7))
    rw [pow_succ D (m+1)]
    exact (Nat.add_le_add_left (hd'.trans h₁) _).trans
      ((Nat.mul_two _).symm.le.trans (Nat.mul_le_mul_left _ hd))
  exact_mod_cast h₄

set_option maxHeartbeats 700000 in
theorem height_variance (K : Type) [Field K] [NumberField K] (a J m : ℕ) (C : ℝ) :
    ∃ n : ℕ, ∀ᶠ D : ℕ in atTop, ∀ i : ℕ, D^n ≤ 2^i →
      let s := (D:ℝ)^(m+7)
      let V := ((2^i : ℕ):ℝ)^Module.finrank ℚ K
      2 ≤ V ∧ 2*(s^3*(2*C*tileHeight a J s))^2 ≤ V := by
  let M := 2*(2*C*((a:ℝ)^5)^J)^2
  let n := (m+7)*((3+6*J)*2+1)
  have hn : n ≠ 0 := by unfold n; positivity
  refine ⟨n,?_⟩
  filter_upwards [eventually_ge_atTop 2,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop M)] with D hD hM
  intro i hp
  let s := (D:ℝ)^(m+7)
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have h₁ : (D:ℝ) ≤ s := le_self_pow₀ hd (by omega)
  have h₂ : (D:ℝ)^n ≤ ((2^i : ℕ):ℝ) := by exact_mod_cast hp
  have h₃ : (2:ℝ) ≤ ((2^i : ℕ):ℝ) :=
    (Nat.ofNat_le_cast.mpr hD).trans ((le_self_pow₀ hd hn).trans h₂)
  have hu : ((2^i : ℕ):ℝ) ≤ ((2^i : ℕ):ℝ)^Module.finrank ℚ K :=
    le_self_pow₀ (by linarith) Module.finrank_pos.ne'
  refine ⟨h₃.trans hu,le_trans ?_ (h₂.trans hu)⟩
  have he : tileHeight a J s = ((a:ℝ)^5)^J * s^(6*J) := by
    unfold tileHeight
    rw [pow_mul s 6 J,← mul_pow]
    apply congrArg (·^J)
    ring
  unfold n
  rw [pow_mul (D:ℝ) (m+7)]
  change 2*(s^3*(2*C*tileHeight a J s))^2 ≤ s^_
  rw [he,pow_succ' s ((3+6*J)*2)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hM.trans h₁)
    (pow_nonneg ((zero_le_one.trans hd).trans h₁) _))
  unfold M
  rw [pow_mul s (3+6*J),pow_add]
  ring

end SarnakK.PrimeTransfer.MarkGraph
