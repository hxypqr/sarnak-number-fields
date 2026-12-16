module

public import SarnakK.MixedKCriterion
public import SarnakK.PhaseKWindowSlope

/-!
# The mixed comparison criterion on a marked window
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




open MarkGraph OrdinaryLaw Filter


set_option maxHeartbeats 1400000 in
theorem mixed_window (R : ArchPeriod K) (A : BallSupply K) {a b : ℕ}
    (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L R₀ C α γ d : ℝ} (hL : 0 < L) (hr : 0 < R₀) (_hc : 0 < C)
    (hα : 0 < α) (hγ : 0 < γ) (hd : 0 < d) (M₀ : ℝ) (r k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D p j : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → 0 < p → D^(p*100) ≤ 2^i → 8+12*r+k+12 ≤ j →
      let h := v*H
      let T := X/(h:ℝ)
      let Y := T^dK
      let U := (D:ℝ)^p
      ∀ {Z : Finset (𝓞 K)} {E : Arcs Z (A.T (2^u))} {F : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {θ : ℝ} {G : Arcs Z (A.T (2^u))},
      Rich Z (A.T (2^u)) E F h (2^u) N L X R₀ C θ → 0 < (A.T (2^u)).card →
      R.JointPackets E (α*Y) M₀ (γ*Y) (primeError (2^u)) X (d*X/h) j →
      G ⊆ E → U⁻¹*(α*Y)*((A.T (2^u)).card:ℝ)^2 ≤ (G.card:ℝ) →
      ∀ (M : Fin r → J → ℝ) (law : SkewLaw r) (D₀ S : ℝ)
        (g : ↥Z → (J → ℝ) → (Fin r → ℝ) × ℝ),
      ‖M‖ ≤ X^k → law.B ≠ 0 → 2*law.scale ≤ U → 0 ≤ D₀ →
      cost law (cost law D₀) ≤ U → S ≤ U →
      Compared G law M g (logDisplacement T) D₀ →
      AffineDifferences G law M g (logDisplacement T) S →
      ∃ w : Fin r → ℤ, w ≠ 0 ∧ (∀ i, |(w i:ℝ)| ≤ threshold (D^p) r + 1) ∧
        ‖transposed M w‖ < 2*(threshold (D^p) r:ℝ) := by
  let c := max R.rounding (max (dK:ℝ) (max (16*L*R₀) (max d (max M₀ (max (C/α) (γ/α))))))
  filter_upwards [packet_room (J₀:=J₀) (B:=B) ha hb v hv (max (r:ℝ) c),eventually_gt_atTop (0:ℝ)]
    with X hs hX
  intro i u H D p j hw hi hp hpow hj h T Y U Z E F N θ G he hcard ht hG hdense M law D₀ S g hM hlaw hscale hD hcost hS hcomp hdiff
  obtain ⟨hh,hc',hu,hT,hx,herr⟩ := hs hw hi hp hpow
  obtain ⟨hdim,hc'⟩ := max_le_iff.mp hc'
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
  have hd' : d*X/h ≤ U*T := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right h₄ (by unfold h; positivity)
  have hz' := hz.trans (mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ α*Y))
  exact ht.mixed_obstruction (U:=D^p) hdis (by rw [Nat.cast_pow]; exact hu)
    (by rw [Nat.cast_pow]; exact hT) hx hj (by rw [Nat.cast_pow]; exact h₁)
    (by rw [Nat.cast_pow]; exact h₂) (by positivity) (by rw [Nat.cast_pow]; exact h₃)
    (by positivity) (by rw [Nat.cast_pow]; exact hd') he' (by rw [Nat.cast_pow]; exact herr)
    (by positivity) (Nat.cast_pos.mpr hcard) (by rw [Nat.cast_pow]; exact h₅)
    (by rw [Nat.cast_pow]; exact hz') (by positivity) (by rw [Nat.cast_pow]; exact hw')
    hG (by rw [Nat.cast_pow]; exact hdense) hM (by rw [Nat.cast_pow]; exact hdim) hlaw
    (by rw [Nat.cast_pow]; exact hscale) hD (by rw [Nat.cast_pow]; exact hcost)
    (by rw [Nat.cast_pow]; exact hS) hcomp hdiff

end SarnakK.PrimeTransfer.ArchPeriod
