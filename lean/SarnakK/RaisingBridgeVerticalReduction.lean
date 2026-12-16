module

public import SarnakK.RaisingBridgeVerticalDrop

/-!
# The reduction to one central direction with a common nonzero mode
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


theorem VerticalReduction.of_centers (h : VerticalReduction A e a b)
    (hA : ThinBall A) (ha : 0 < a) (hb : 1 < b) (hcent : ∀ r s, CenterLift r s) :
    NoHorizontalReduction A e a b := by
  intro B hB J hJ L β c hL hβ hc r s
  obtain ⟨t,q,N,M,R,ht,hq,hN,hM,h⟩ := h B hB J hJ L β c hL hβ hc r s
  obtain ⟨v,hv,hv'⟩ := marked_vertical_drop hA e ha hb hL hβ hc B J (hcent r s)
  let m := max (v*M+M) (v*VerticalLine.order r s+verticalDegree r s)
  have h₀ : v*M ≤ m := (Nat.le_add_right _ _).trans (le_max_left _ _)
  have h₁ : M ≤ m := (Nat.le_add_left _ _).trans (le_max_left _ _)
  have h₂ : v*VerticalLine.order r s ≤ m := (Nat.le_add_right _ _).trans (le_max_right _ _)
  have h₃ : verticalDegree r s ≤ m := (Nat.le_add_left _ _).trans (le_max_right _ _)
  refine ⟨t,v*q,v*N,m,R,ht,by positivity,by positivity,hM.trans_le h₁,?_⟩
  filter_upwards [h,hv',eventually_gt_atTop (0:ℝ)] with X hred hchoice hx
  intro i u H hw hgrid P hp hm D hd hpow hf
  have hD : 0 < D := by omega
  rw [pow_mul] at hpow hf
  rcases hchoice hw P hp hm hd hf with hvert|hlow
  · have hle : (D^v)^M ≤ D^m := by rw [← pow_mul]; exact Nat.pow_le_pow_right hD h₀
    rcases hred hw hgrid P hp hm _ (hd.trans (Nat.le_self_pow hv.ne' _)) hpow hvert with hh|hh
    · exact Or.inl (hh.raise hx.le (Nat.cast_nonneg _) (by positivity) hle)
    exact Or.inr (hh.mono hx.le le_rfl h₁ (by positivity) hle)
  exact Or.inr (hlow.mono hx.le le_rfl h₃ (by positivity)
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right hD h₂))

end SarnakK.PrimeTransfer
