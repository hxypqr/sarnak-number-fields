module

public import SarnakK.RaisingBridgeNilSelect

/-!
# It suffices to descend on a single common group
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open Hecke
variable {A : BallSupply K} {P : Finset (𝓞 K)} {a b B J i u H D R : ℕ}
    {L X β c : ℝ} {e : Coordinates K}

theorem CommonNilReduction.reduce (h : CommonNilReduction A e a b) (ha : 0 < a) :
    NilReduction A e a b := by
  intro B hB J hJ L β c hL hβ hc r s
  obtain ⟨N,M,R,hN,hM,hr⟩ := h B hB J hJ L β c hL hβ hc r s
  let E := lawExponent (r+1) s+2
  have hE : 0 < E := by unfold E; omega
  have h₁ : E ≤ E*M+s := (Nat.le_mul_of_pos_right _ hM).trans (Nat.le_add_right _ _)
  have h₂ : M ≤ E*M+s := (Nat.le_mul_of_pos_left _ hE).trans (Nat.le_add_right _ _)
  refine ⟨E*N,E*M+s,R,by positivity,by positivity,?_⟩
  filter_upwards [hr,eventually_gt_atTop (0:ℝ),
    primary_eventually ha (eventually_ge_atTop 1)] with X ht hx hi
  intro i u H hw hg P hp hm D hd hpow hf
  have hi' := hi hw
  have hd' : 2 ≤ D := by omega
  have hD : 0 < D := by omega
  have hu : i+1 ≤ D^E := hd.trans (Nat.le_self_pow hE.ne' _)
  have hv : (D^E)^N ≤ 2^i := (pow_mul D E N).symm.le.trans hpow
  have hl : (D^E)^M ≤ D^(E*M+s) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hD (Nat.le_add_right _ _)
  rcases hf.select_law hx hd' with hlow|hcommon
  · exact Or.inr (hlow.mono hx.le le_rfl (Nat.le_add_left _ _) (by positivity)
      (Nat.pow_le_pow_right hD h₁))
  rcases ht hw hg P hp hm _ hu hv hcommon with htop|hlow
  · exact Or.inl (htop.raise hx.le (Nat.cast_nonneg _) (by positivity) hl)
  exact Or.inr (hlow.mono hx.le le_rfl h₂ (by positivity) hl)

theorem top_cells_of_common_laws {T : Finset Letter} (ht : IntegralLetters T)
    (d : Grades) (hA : ThinBall A)
    (h : ∀ a : ℕ, 0 < a → ∃ b : ℕ, 1 < b ∧ CommonNilReduction A e a b ∧
      ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
        ∀ L : ℝ, 1 < L → ∀ R : ℕ, ArchInput A a b B J L R) :
    TowerTopCells A e (weightedWaves e T d) := by
  refine ComparisonInput.top_cells ?_ hA ht d
  intro a ha
  obtain ⟨b,hb,hred,harch⟩ := h a ha
  exact ⟨b,hb,hred.reduce ha,harch⟩

end SarnakK.PrimeTransfer
