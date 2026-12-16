module

public import SarnakK.RaisingBridgeMarked
public import SarnakK.RaisingBridgeTopRate

/-!
# A marked estimate with controlled thresholds

The prime exponents and the number of ordered factors stay fixed.
Only the number of half spaces and the required tolerance vary from
one iteration to the next.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

def TowerMarkedDecay (A : BallSupply K) (e : Coordinates K)
    (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ a : ℕ, 0 < a → ∃ b : ℕ, 1 < b ∧ ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L : ℝ, 1 < L → ∀ k : ℕ → ℕ, TowerBound k →
    ∀ ε : ℕ → ℝ, (∀ m, 0 < ε m) → RealTowerBound (fun m => (ε m)⁻¹) →
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ m : ℕ, ∀ X : ℝ, (T m : ℝ) ≤ X →
    ∀ i u H : ℕ, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
        SlideBound e S (k m) (level P (orderedMass (A.T (2^u)) 1) J) L X H (ε m)

variable {A : BallSupply K} {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

theorem TowerMarkedDecay.qualitative (h : TowerMarkedDecay A e S) : MarkedDecay A e S := by
  intro a ha
  obtain ⟨b,hb,h₁⟩ := h a ha
  refine ⟨b,hb,?_⟩
  intro B hB J hJ k L ε hL he
  obtain ⟨T,_,ht⟩ := h₁ B hB J hJ L hL _ (TowerBound.const k)
    (fun _ => ε) (fun _ => he) (RealTowerBound.const _)
  filter_upwards [eventually_ge_atTop (T 0:ℝ)] with X hx
  exact ht 0 X hx

theorem slide_inv_bound {ε : ℕ → ℝ} (hp : ∀ m, 0 < ε m)
    (hb : RealTowerBound (fun m => (ε m)⁻¹)) (C : ℝ) :
    RealTowerBound (fun m => ((ε m/2)/C)⁻¹) := by
  have hs := (RealTowerBound.const C).mul hb.inv_half
    (fun m => (inv_pos.mpr (half_pos (hp m))).le)
  exact hs.mono fun m => by rw [inv_div,div_eq_mul_inv]

theorem slide_thresholds (K : Type) [Field K] [NumberField K]
    (D : ℕ) (C B : ℝ) {c ε : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) (hp : ∀ m, 0 < ε m)
    (bc : RealTowerBound (fun m => (c m)⁻¹)) (be : RealTowerBound (fun m => (ε m)⁻¹)) :
    ∃ U : ℕ → ℕ, TowerBound U ∧ ∀ m : ℕ,
      (D:ℝ)/c m ≤ U m ∧ C*(1+2^(Module.finrank ℚ K)*((ε m/2)/B^2)⁻¹) ≤ (U m:ℝ) := by
  have he := slide_inv_bound hp be (B^2)
  have hn (m) : 0 ≤ ((ε m/2)/B^2)⁻¹ := by have := hp m; positivity
  have hh := (RealTowerBound.const ((2:ℝ)^Module.finrank ℚ K)).mul he hn
  have hh' := (RealTowerBound.const 1).add hh
  obtain ⟨U,hU,hu⟩ := (RealTowerBound.const C).mul hh' (fun m => by have := hn m; positivity)
  obtain ⟨V,hV,hv⟩ := (RealTowerBound.const (D:ℝ)).mul bc
    (fun m => (inv_pos.mpr (hc m)).le)
  refine ⟨_,hU.add hV,?_⟩
  intro m
  rw [Nat.cast_add,div_eq_mul_inv]
  exact ⟨(hv m).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)),
    (hu m).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))⟩

theorem matched_index_bound (K : Type) [Field K] [NumberField K] :
    ∀ᶠ t : ℕ in atTop, (t:ℝ) ≤ gridRadius K t := by
  filter_upwards [gridRadius_power K 1] with t ht
  rw [pow_one] at ht
  exact (Nat.cast_le.mpr Nat.lt_two_pow_self.le).trans ht

end SarnakK.PrimeTransfer
