module

public import SarnakK.RaisingBridgeTop
public import SarnakK.RaisingBridgeSlideCell

/-!
# Reduction of the top endpoint to sliding marked sums

The ambient lower bound dominates every fixed product of the dyadic
scales. This leaves an arbitrarily large annulus after all marks have
been lowered, uniformly for every side and every substantial cell.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

def SlideCells (A : BallSupply K) (e : Coordinates K) (S : Set (𝓞 K → ℂ))
    (good : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ D : ℕ, 1 < D → ∃ B J : ℕ, D ≤ B ∧ 2 ≤ J ∧
    ∀ L : ℝ, 1 < L → ∀ k : ℕ, ∀ ξ c ε : ℝ, 0 < ξ → 0 < c → 0 < ε →
    ∀ᶠ t : ℕ in atTop, ∀ h : ℕ, (∃ a : ℕ, h = 2^a) → t^8 ≤ h → h ≤ (t+1)^19 → h ≤ 2^t →
      D^7 ≤ t → ∀ Y : ℝ, gridRadius K (D*t) ≤ Y → good D t Y →
      ∀ i ∈ Finset.Ico t (D*t), ∀ P, A.Cell i ξ c P →
      ∀ u ∈ Finset.Ico (B*t) (D*(B*t)),
      SlideBound e S k (level P (orderedMass (A.T (2^u)) 1) J)
        L (towerSide i h (J-1)*Y) (towerSide i h (J-1)) ε

theorem bottom_radius (K : Type) [Field K] [NumberField K] {D : ℕ} (hD : 1 < D)
    (B J : ℕ) (T : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ {Y : ℝ} {h i u : ℕ}, gridRadius K (D*t) ≤ Y →
    0 < h → i ≤ D*t → u ≤ D*(B*t) →
      T ≤ Y ∧ T ≤ h*Y/((2^i : ℕ) : ℝ)^J/((2^u : ℕ) : ℝ) := by
  have hpow : Tendsto (fun t : ℕ => ((2^t : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  filter_upwards [hpow.eventually (eventually_ge_atTop T),
    gridRadius_power K (D*B+1+D*J),(gridRadius_tendsto K).eventually
      (eventually_ge_atTop T)] with t ht hc hT
  intro Y h i u hY hh hi hu
  have hbase := (gridRadius_mono K (Nat.le_mul_of_pos_left t (by omega : 0 < D))).trans hY
  have hy := (Real.exp_pos _).trans_le hbase
  refine ⟨hT.trans hbase,ht.trans ?_⟩
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hc.trans (hbase.trans (le_mul_of_one_le_left hy.le
    (show (1:ℝ) ≤ h by exact_mod_cast hh))))
  push_cast
  rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  have hm := Nat.mul_le_mul_right J hi
  linarith only [hm,hu]

set_option maxHeartbeats 1200000 in
theorem CutModel.top_of_slides {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
    {A : BallSupply K} {good : ℕ → ℕ → ℝ → Prop}
    (model : CutModel e S) (htop : SlideCells A e S good) : TopCells A e S good := by
  intro L hL D hD
  obtain ⟨B,J,hB,hJ,hslide⟩ := htop D hD
  refine ⟨B,J,hB,hJ,?_⟩
  intro k ξ c ε hξ hc he
  let W := (2:ℝ)^J*(8*L)
  have hw : 1 < W := by
    have hh := le_mul_of_one_le_left (show 0 ≤ 8*L by linarith)
      (one_le_pow₀ (n := J) (by norm_num : 1 ≤ (2:ℝ)))
    unfold W
    linarith
  obtain ⟨T,δ,hd,hs⟩ := model.sliding hw he J
  obtain ⟨_,_,hpieces⟩ := A.dyadic_lower
  obtain ⟨N,hN⟩ := eventually_atTop.1 hpieces
  filter_upwards [hslide (2*(4*W)) (by linarith) (k+2*dK) ξ c δ hξ hc hd,
    bottom_radius K hD B J T,eventually_ge_atTop N] with t hcell hrad ht
  intro h hpow h₁ h₂ h₃ h₄ Y hY hg i hi P hp F hf u hu
  have hside : 0 < towerSide i h (J-1) := by
    obtain ⟨m,rfl⟩ := hpow
    unfold towerSide
    positivity
  have hi' := (Finset.mem_Ico.mp hi).2
  obtain ⟨hu',hu''⟩ := Finset.mem_Ico.mp hu
  have hiu := hi'.trans_le ((Nat.mul_le_mul_right t hB).trans hu')
  obtain ⟨hYT,hx⟩ := hrad hY hside hi'.le hu''.le
  have hq := (hN u (ht.trans ((Finset.mem_Ico.mp hi).1.trans hiu.le))).1
  exact hs hYT hside hiu hp hq hx
    (hcell h hpow h₁ h₂ h₃ h₄ Y hY hg i hi P hp u hu) F hf

end SarnakK.PrimeTransfer
