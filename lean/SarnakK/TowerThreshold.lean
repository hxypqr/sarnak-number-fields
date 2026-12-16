module

public import SarnakK.TowerCosts
public import SarnakK.HeckeBridgeSize
public import SarnakK.RaisingBridgeDyadic

/-!
# Effective height thresholds from one extra power of the dyadic index
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators


def TowerEventually (P : ℕ → ℕ → Prop) : Prop :=
  ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ m i : ℕ, T m ≤ i → P m i

namespace TowerEventually

variable {P Q : ℕ → ℕ → Prop}

theorem of_fixed {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) :
    TowerEventually (fun _ i => p i) := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp h
  exact ⟨_,TowerBound.const t,fun _ => ht⟩

theorem mono (hp : TowerEventually P) (h : ∀ m i, P m i → Q m i) :
    TowerEventually Q := by
  obtain ⟨T,hT,ht⟩ := hp
  exact ⟨T,hT,fun m i hi => h m i (ht m i hi)⟩

theorem and (hp : TowerEventually P) (hq : TowerEventually Q) :
    TowerEventually (fun m i => P m i ∧ Q m i) := by
  obtain ⟨T,hT,ht⟩ := hp
  obtain ⟨V,hV,hv⟩ := hq
  exact ⟨_,hT.maximum hV,fun m i hi => ⟨ht m i ((le_max_left _ _).trans hi),
    hv m i ((le_max_right _ _).trans hi)⟩⟩

theorem index {C : ℕ → ℝ} (hC : RealTowerBound C) :
    TowerEventually (fun m i => C m ≤ (i:ℝ)) := by
  obtain ⟨f,hf,h⟩ := hC
  exact ⟨f,hf,fun m i hi => (h m).trans (Nat.cast_le.mpr hi)⟩

theorem grid (K : Type) [Field K] [NumberField K] {C : ℕ → ℝ} (hC : RealTowerBound C) :
    TowerEventually (fun m i => C m ≤ gridRadius K i) := by
  apply ((index hC).and (of_fixed (gridRadius_power K 1))).mono
  intro m i hi
  rw [pow_one] at hi
  exact hi.1.trans ((Nat.cast_le.mpr Nat.lt_two_pow_self.le).trans hi.2)

theorem absorb {C : ℕ → ℝ} (hC : RealTowerBound C) (k : ℕ) {r : ℝ} (hr : 1 < r) :
    TowerEventually (fun m i => C m * ((i:ℝ)+1)^k ≤ r^i) := by
  have hr' := zero_lt_one.trans hr
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt (k+1) hr).comp
    (tendsto_add_atTop_nat 1)
  apply ((index hC).and (of_fixed ((tendsto_order.mp ht).2 _ (inv_pos.mpr hr')))).mono
  intro m i hi
  have hv := hi.2
  change ((↑(i+1:ℕ):ℝ)^(k+1) / r^(i+1)) < r⁻¹ at hv
  rw [Nat.cast_add,Nat.cast_one,pow_succ r,← div_div,← one_div r,
    div_lt_div_iff_of_pos_right hr',div_lt_iff₀ (pow_pos hr' _),one_mul,pow_succ'] at hv
  exact (mul_le_mul_of_nonneg_right (hi.1.trans (by linarith : (i:ℝ) ≤ i+1))
    (by positivity)).trans hv.le

end TowerEventually

end SarnakK.Hecke
