module

public import SarnakK.MixedKScale

/-!
# An effective mixed obstruction for a dense graph of two-step comparisons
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

variable {r k : ℕ} {M : Fin r → Fin (Module.finrank ℚ K) → ℝ}
  {law : SkewLaw r} {D S : ℝ}
  {g : ↥Z → (Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ}



set_option maxHeartbeats 2000000 in
theorem JointPackets.mixed_obstruction {U j : ℕ} {X v e : ℝ}
    (hp : R.JointPackets E Y C W e X v j) (hd : R.Displaced E Δ T B)
    (hu : 128 ≤ (U:ℝ)) (ht : (U:ℝ)^20 ≤ T) (hx : T ≤ X) (hj : 8+12*r+k+12 ≤ j)
    (hr : R.rounding ≤ U) (hk : (dK:ℝ) ≤ U)
    (hb : 0 ≤ B) (hb' : B ≤ U)
    (hv : 0 ≤ v) (hv' : v ≤ U*T) (he : 0 ≤ e) (he' : e ≤ ((U:ℝ)^5)⁻¹)
    (hy : 0 < Y) (hq : 0 < (Q.card:ℝ))
    (hc : C ≤ U) (hz : (Z.card:ℝ) ≤ U*Y) (hw : 0 ≤ W) (hw' : W ≤ U*Y)
    (hF : F ⊆ E) (hdense : (U:ℝ)⁻¹*Y*(Q.card:ℝ)^2 ≤ (F.card:ℝ))
    (hM : ‖M‖ ≤ X^k) (hdim : (r:ℝ) ≤ U) (hlaw : law.B ≠ 0)
    (hscale : 2*law.scale ≤ U) (hD : 0 ≤ D)
    (hcost : cost law (cost law D) ≤ U) (hS : S ≤ U)
    (hcomp : Compared F law M g Δ D) (ha : AffineDifferences F law M g Δ S) :
    ∃ w : Fin r → ℤ, w ≠ 0 ∧ (∀ i, |(w i:ℝ)| ≤ threshold U r + 1) ∧
      ‖transposed M w‖ < 2*(threshold U r:ℝ) := by
  have h : 1 ≤ (U:ℝ) := by linarith
  have h₀ : 0 < (U:ℝ) := by linarith
  have hT := (one_le_pow₀ h (n:=20)).trans ht
  have ht' : 0 < T := by linarith
  have hX := ht'.trans_le hx
  let ρ := (T*(U:ℝ)^6)⁻¹
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ 1/2 := by
    rw [show ρ = 1/(T*(U:ℝ)^6) from (one_div _).symm]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (show 2 ≤ (U:ℝ) by linarith).trans ((le_self_pow₀ h (by decide : 6 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hT))
  have hδ : (X^j)⁻¹ ≤ (T*(U:ℝ)^20)⁻¹ := by
    apply inv_anti₀ (by positivity)
    apply le_trans _ (pow_le_pow_right₀ (hT.trans hx) (by omega : 2 ≤ j))
    rw [sq]
    exact mul_le_mul hx (ht.trans hx) (by positivity) hX.le
  have hδ' : (X^j)⁻¹ ≤ ρ := hδ.trans (inv_anti₀ (by positivity : 0 < T*(U:ℝ)^6)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide : 6 ≤ 20)) ht'.le))
  have herr : v*ρ + 3*e ≤ 4/(U:ℝ)^5 := by
    calc
      _ ≤ (U:ℝ)*T*ρ + 3*((U:ℝ)^5)⁻¹ := by gcongr
      _ = _ := by unfold ρ; field_simp; ring
  have hpp : 0 < U^6 := pow_pos (Nat.cast_pos.mp h₀) _

  have hU : 0 < U := Nat.cast_pos.mp h₀
  have hU' : (U:ℝ) ≤ X := (le_self_pow₀ h (by decide : 20 ≠ 0)).trans (ht.trans hx)
  have hN := threshold_bound (r:=r) hu
  have hN' : 0 < threshold U r := Nat.cast_pos.mp (h₀.trans_le hN)
  by_contra! hn
  have hsep : separated M (threshold U r) := hn
  have hprec : 0 ≤ precision U r := by unfold precision; positivity
  obtain ⟨a,b,t,hnorm,hslab⟩ := hcomp.normalized ha hD hlaw
    ((hscale.trans hN).trans (le_add_of_nonneg_right zero_le_one)) hN' hsep hprec
    (scalar_precision hu hcost hS)
  have hsep' : separated M (denominator U r) := by
    intro w hne hb₀
    have hd' : (denominator U r:ℝ) ≤ threshold U r := by
      unfold threshold
      push_cast
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)
    exact (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 2)).trans
      (hsep w hne (fun i => (hb₀ i).trans (add_le_add hd' le_rfl)))
  have h8 : 2 ≤ U^8 := by
    have h' : (2:ℝ) ≤ U := by linarith
    exact (Nat.cast_le (α:=ℝ)).mp (by push_cast; exact h'.trans (le_self_pow₀ h (by decide)))
  have hh : 0 < U^12 := by positivity
  have hm := (hd.subset hF).slab_bound (hp.2 ρ hδ' hρ') hF (by positivity)
    (hδ'.trans hρ') hρ hρ' ht' hpp h8 hh hslab hnorm (by
      rw [Fintype.card_fin]; exact hsep') (by
      rw [Fintype.card_fin,Nat.cast_pow]
      exact phase_accuracy hu ht' hx hU' hdim hk R.rounding_pos.le hr (norm_nonneg _) hM hj)
    (by rw [Nat.cast_pow]; exact PacketScale.lower hu ht hr) (by
      rw [Fintype.card_fin,Nat.cast_pow]
      have h' := precision_loss hu hdim hcost
      apply le_trans _ (PacketScale.accuracy hu ht R.rounding_pos.le hr hk hb hb')
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h' (by positivity)) le_rfl) (by positivity))
  rw [Nat.cast_pow] at hm
  have hden := PacketScale.density hu hy hc (Nat.cast_nonneg _) hz hw hw' (by positivity) herr
  apply (hm.trans_lt hden).not_ge
  apply le_trans _ (mul_le_mul_of_nonneg_left hdense (by positivity : 0 ≤ Y/(Q.card:ℝ)^2))
  apply le_of_eq
  field_simp

end SarnakK.PrimeTransfer.ArchPeriod
