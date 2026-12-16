module

public import SarnakK.PhaseKRoom
public import SarnakK.PlaneKAbelian

/-!
# Automatic slope control on every rich graph at the marked scale
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

variable {R : ArchPeriod K} {χ : R.Torus →ₜ* Circle}
  {a u : Fin (Module.finrank ℚ K) → ℝ} {δ ρ Y C W ε η T B L : ℝ} {P : ℕ}
  {Z Q : Finset (𝓞 K)} {E F : Arcs Z Q}

variable {Δ : ((↥Z × ↥Q) × (↥Z × ↥Q)) → Fin (Module.finrank ℚ K) → ℝ}

open Flatten



open MarkGraph OrdinaryLaw Filter


theorem NoSlope_weaken {θ θ' S : ℝ} (h : NoSlope E Δ Y Q.card θ S)
    (hy : 0 < Y) (ht : θ ≤ θ') : NoSlope E Δ Y Q.card θ' S := by
  intro F hF hc
  exact h F hF (le_trans (by gcongr) hc)

set_option maxHeartbeats 1400000 in
theorem slope_window (R : ArchPeriod K) (A : BallSupply K) {a b : ℕ}
    (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L R₀ C α γ d : ℝ} (hL : 0 < L) (hr : 0 < R₀) (_hc : 0 < C)
    (hα : 0 < α) (hγ : 0 < γ) (hd : 0 < d) (M₀ : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D p j : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → 0 < p → D^(p*100) ≤ 2^i → 2 ≤ j →
      let h := v*H
      let T := X/(h:ℝ)
      let Y := T^dK
      let U := (D:ℝ)^p
      ∀ {Z : Finset (𝓞 K)} {E : Arcs Z (A.T (2^u))} {F : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {θ : ℝ},
      Rich Z (A.T (2^u)) E F h (2^u) N L X R₀ C θ → 0 < (A.T (2^u)).card →
      R.JointPackets E (α*Y) M₀ (γ*Y) (primeError (2^u)) X (d*X/h) j →
      (Z.card:ℝ) ≤ C/α*(α*Y) ∧
      (1/(α*Y))*(2*(2*primeError (2^u))^2)*(γ*Y) ≤ U⁻¹ ∧
      NoSlope E (logDisplacement T) (α*Y) (A.T (2^u)).card U⁻¹ (U^16) := by
  let c := max R.rounding (max (dK:ℝ) (max (16*L*R₀) (max d (max M₀ (max (C/α) (γ/α))))))
  filter_upwards [packet_room (J₀:=J₀) (B:=B) ha hb v hv c,eventually_gt_atTop (0:ℝ)]
    with X hs hX
  intro i u H D p j hw hi hp hpow hj h T Y U Z E F N θ he hcard ht
  obtain ⟨hh,hc',hu,hT,hx,herr⟩ := hs hw hi hp hpow
  change c ≤ U at hc'
  unfold c at hc'
  simp only [max_le_iff] at hc'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hc'
  have hY : 0 < Y := by unfold Y T h; positivity
  have hw' : γ*Y ≤ U*(α*Y) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hα).mp h₇) hY.le
  have hz : (Z.card:ℝ) ≤ C/α*(α*Y) := by
    rw [← mul_assoc,div_mul_cancel₀ _ hα.ne']
    unfold Y T
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by unfold h; positivity)]
    exact he.pack
  have he' : 0 ≤ primeError (2^u) := by unfold primeError; positivity
  have hgap := h₃.trans ((le_self_pow₀ (by linarith : 1 ≤ U) (by decide : 20 ≠ 0)).trans hT)
  have hdis := rich_displaced R hL hX hr hh he hgap
  refine ⟨hz,normalized_error hu (by positivity) hw' he' herr,?_⟩
  have hd' : d*X/h ≤ U*T := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right h₄ (by unfold h; positivity)
  have hz' := hz.trans (mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ α*Y))
  have hno := ht.noSlope (U:=D^p) hdis (by rw [Nat.cast_pow]; exact hu)
    (by rw [Nat.cast_pow]; exact hT) hx hj (by rw [Nat.cast_pow]; exact h₁)
    (by rw [Nat.cast_pow]; exact h₂) (by positivity) (by rw [Nat.cast_pow]; exact h₃)
    (by positivity) (by rw [Nat.cast_pow]; exact hd') he' (by rw [Nat.cast_pow]; exact herr)
    (by positivity) (Nat.cast_pos.mpr hcard) (by rw [Nat.cast_pow]; exact h₅)
    (by rw [Nat.cast_pow]; exact hz') (by positivity) (by rw [Nat.cast_pow]; exact hw')
  simpa only [Nat.cast_pow] using hno

end SarnakK.PrimeTransfer.ArchPeriod
