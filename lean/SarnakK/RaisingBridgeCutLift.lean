module

public import SarnakK.RaisingBridgeCutRows
public import SarnakK.RaisingBridgeDyadic

/-!
# Raising the actual clipped wave dictionaries

For a fixed wave family with polynomial nets, the dyadic prime supply
provides all arithmetic hypotheses. The tolerance in the single-box
directional approximation may be chosen after the cost constants.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

abbrev cutMesh (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k : ℕ) (L Y : ℝ) (h : ℕ) :=
  meshWords e L Y h (cutWords e S k h)

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

set_option maxHeartbeats 1300000 in
theorem CutModel.raise (model : CutModel e S) (H : BallSupply K)
    {L a : ℝ} (hL : 1 < L) (ha : 1 < a) (ha₂ : a ≤ 2)
    (hn : ∀ n, H.T n ⊆ annulus K a n) :
    ∃ c R : ℝ, 1 ≤ c ∧ 0 < R ∧ ∀ (k l : ℕ) {A W G ε B : ℝ},
    0 < A → c*A ≤ W → W*R ≤ G → 0 < ε → 0 ≤ B →
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ i : ℕ in atTop, ∀ {h : ℕ} {Y : ℝ},
      (∃ m : ℕ, h = 2^m) → ((i:ℝ)+1)^7 ≤ h → Real.log h ≤ B*((i:ℝ)+1) →
      gridRadius K i ≤ Y →
      CutApproximation e S (k+2*dK) l (H.T (2^i)) (2^i*h) t →
      ∀ X : 𝓞 K → ℂ, WaveCost (cutMesh e S k L Y h) A X →
      ∃ X' : 𝓞 K → ℂ, WaveCost (cutMesh e S l (a^3*L) Y (2^i*h)) W X' ∧
        Nonempty (RoundedLift (H.T (2^i)) X X' ε G) := by
  obtain ⟨J,hJ,hband⟩ := dyadic_band H hn
  obtain ⟨c,R,hc,hR,hlift⟩ := late_raising e hL ha ha₂
  refine ⟨c,R,hc,hR,?_⟩
  intro k l A W G ε B hA hW hG he hB
  obtain ⟨ρ,t,hρ,ht,hstep⟩ := hlift hA hW he
  obtain ⟨r,hr⟩ := model.cover k
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hr hρ)
  refine ⟨t,ht,?_⟩
  filter_upwards [hband,hstep r hJ.le hB,gridRadius_power K (2*dK+1),eventually_ge_atTop m]
    with i hb hs hy hi
  intro h Y hpow hh hlog hY hapx X hX
  have hh' : 0 < h := by obtain ⟨j,rfl⟩ := hpow; positivity
  have him : (i:ℝ)+1 ≤ h := (le_self_pow₀
    (le_add_of_nonneg_left (Nat.cast_nonneg i)) (by decide : 7 ≠ 0)).trans hh
  have hmh : m ≤ h := hi.trans (Nat.cast_le.mp ((le_add_of_nonneg_right zero_le_one).trans him))
  obtain ⟨X',hX',⟨D⟩⟩ := hs hh' hh hlog (hy.trans hY) (hb hpow hY)
    (cutWords e S k h) (cutWords e S l (2^i*h)) (hm h hmh)
    (cutWords_unit model.unit) (cutWords_unit model.unit) model.cut_active
    (fun M _ => hapx.rows model.affine hh' M) X hX
  have hW' := (mul_pos (zero_lt_one.trans_le hc) hA).trans_le hW
  exact ⟨X',hX',⟨D.enlarge (mul_pos hW' hR).le hG⟩⟩

end SarnakK.PrimeTransfer
