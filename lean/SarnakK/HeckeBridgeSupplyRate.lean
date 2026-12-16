module

public import SarnakK.TowerThreshold
public import SarnakK.HeckeBridgeBudget
public import SarnakK.HeckeBridgeProfiles

/-!
# Quantitative control of the changing prime windows

Only a lower cardinality estimate is required for the shrinking balls.
The fixed outer ball supplies the upper estimate for all of them.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def BallSupply.ControlledSupply (H : ℕ → BallSupply K) : Prop :=
  ∃ J : ℕ → ℝ, (∀ m, 0 < J m) ∧ RealTowerBound J ∧
    TowerEventually (fun m i => ((2^i:ℕ):ℝ)^dK ≤ J m * ((i:ℝ)+1) *
      (((H m).T (2^i)).card : ℝ))

def QuantitativeBalls (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ H : ℕ → BallSupply K, RealTowerBound (fun m => (H m).r⁻¹) →
    BallSupply.ControlledSupply H

variable {A : BallSupply K} {H : ℕ → BallSupply K}

theorem BallSupply.mass_of_count (A : BallSupply K) {J : ℝ} {i : ℕ}
    (hJ : 0 < J) (hc : ((2^i:ℕ):ℝ)^dK ≤ J * ((i:ℝ)+1) * ((A.T (2^i)).card : ℝ)) :
    (A.T (2^i)).Nonempty ∧ (5/4*J)⁻¹ / ((i:ℝ)+1) ≤ realMass (A.T (2^i)) := by
  let N := ((2^i:ℕ):ℝ)^dK
  have hN : 0 < N := by unfold N; positivity
  have hp : 0 < (A.T (2^i)).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at hc
    exact hN.not_ge hc
  refine ⟨Finset.card_pos.mp hp,?_⟩
  calc
    _ ≤ (↑(A.T (2^i)).card : ℝ) / (5/4 * N) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),inv_mul_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 5/4)).trans_eq (by ring)
    _ = ∑ _p ∈ A.T (2^i), 1 / (5/4 * N) := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      rw [normN,Complex.norm_natCast]
      have h := A.bounds _ p hp
      exact div_le_div_of_nonneg_left zero_le_one (lt_of_lt_of_le (by positivity) h.2.1) h.2.2

theorem BallSupply.ControlledSupply.lower (hc : BallSupply.ControlledSupply H) :
    ∃ c : ℕ → ℝ, (∀ m, 0 < c m) ∧ RealTowerBound (fun m => (c m)⁻¹) ∧
      TowerEventually (fun m i => ((H m).T (2^i)).Nonempty ∧
        c m / ((i:ℝ)+1) ≤ realMass ((H m).T (2^i))) := by
  obtain ⟨J,hJ,hT,hn⟩ := hc
  refine ⟨fun m => (5/4*J m)⁻¹,fun m => by have := hJ m; positivity,?_,
    hn.mono fun m _ hi => (H m).mass_of_count (hJ m) hi⟩
  simpa only [inv_inv] using (RealTowerBound.const (5/4)).mul hT (fun m => (hJ m).le)

theorem BallSupply.ControlledSupply.shifted (hc : BallSupply.ControlledSupply H)
    (hr : ∀ m, (H m).r ≤ A.r) :
    ∃ c : ℕ → ℝ, ∃ C : ℝ, (∀ m, 0 < c m) ∧ 0 < C ∧
      RealTowerBound (fun m => (c m)⁻¹) ∧
      TowerEventually (fun m k => ∀ ℓ : ℕ, 2*ℓ ≤ k → ∀ j ∈ ({k,k-ℓ} : Finset ℕ),
        ((H m).T (2^j)).Nonempty ∧ c m / ((k:ℝ)+1) ≤ realMass ((H m).T (2^j)) ∧
        realMass ((H m).T (2^j)) ≤ C / ((k:ℝ)+1) ∧ realMass ((H m).T (2^j)) ≤ 1) := by
  obtain ⟨c,hc,ht,N,hN,hl⟩ := hc.lower
  obtain ⟨a,C,_,hC,h⟩ := A.shifted_masses
  obtain ⟨V,hV,hu⟩ := TowerEventually.of_fixed h
  refine ⟨c,C,hc,hC,ht,_,((TowerBound.const 2).mul hN).maximum hV,?_⟩
  intro m k hk ℓ hℓ j hj
  obtain ⟨_,_,hu',h₁⟩ := hu m k ((le_max_right _ _).trans hk) ℓ hℓ j hj
  have hsub : realMass ((H m).T (2^j)) ≤ realMass (A.T (2^j)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (A.subball (H m) (hr m) _)
      (fun _ _ _ => by positivity)
  have hk' := (le_max_left _ _).trans hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  obtain ⟨hne,hl'⟩ := hl m j (by omega)
  have hj' : (j:ℝ)+1 ≤ (k:ℝ)+1 := by exact_mod_cast (show j+1 ≤ k+1 by omega)
  exact ⟨hne,(div_le_div_of_nonneg_left (hc m).le (by positivity) hj').trans hl',
    hsub.trans hu',hsub.trans h₁⟩

end SarnakK.Hecke
