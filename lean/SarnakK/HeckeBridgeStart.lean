module

public import SarnakK.HeckeBridgeProfiles

/-!
# Positive pairing with the full product of the two later marks

The early transfer needs both later ranges unsplit as the length
changes. First pack a single admissible test, then attach both marks
to it using the variance bounds on that same annulus.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

theorem BallSupply.range_variance (e : Coordinates K) {L ε : ℝ} (hL : 1 < L) (hε : 0 < ε) :
    ∃ D₀ N : ℕ, 1 < D₀ ∧ ∀ᶠ X : ℝ in atTop,
    ∀ D t u : ℕ, D₀ ≤ D → N ≤ t → t ≤ u → normCeiling K (D*u)^4 ≤ X →
      harmonicMoment (annulus K L X) (fun n => orderedMass (dyadicRange A.T D t) 1 n - 1) ≤
        ε^2 := by
  obtain ⟨c,hc,h⟩ := annulus_mark_square e hL hε
  obtain ⟨D₀,N,hD₀,hm⟩ := A.large_range_mass (inv_pos.mpr hc)
  refine ⟨D₀,N,hD₀,?_⟩
  filter_upwards [h,eventually_ge_atTop (1 / c^2)] with X hv hX
  intro D t u hD ht htu hx
  have hX' : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hcut : normCeiling K (D*u)^2 ≤ c * X := by
    have h₁ := (div_le_iff₀ (by positivity : 0 < c^2)).mp hX
    have h₂ : normCeiling K (D*u)^4 ≤ (c*X)^2 :=
      hx.trans ((le_mul_of_one_le_right hX'.le h₁).trans_eq (by ring))
    by_contra! hlt
    have h₃ := pow_lt_pow_left₀ hlt (by positivity) (by decide : (2 : ℕ) ≠ 0)
    rw [← pow_mul] at h₃
    exact h₂.not_gt h₃
  let P := dyadicRange A.T D t
  have hm' : c⁻¹ ≤ realMass P := hm _ _ hD ht
  have hp := (inv_pos.mpr hc).trans_le hm'
  have hcap : (realMass P)⁻¹ ≤ c := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hc) hm'
  have hsum : ∑ p ∈ P, (realMass P)⁻¹ / ‖normN p‖ = 1 := by
    calc
      _ = (realMass P)⁻¹ * (∑ p ∈ P, 1 / ‖normN p‖) := by
        rw [Finset.mul_sum]
        simp only [← mul_div_assoc,mul_one]
      _ = _ := inv_mul_cancel₀ hp.ne'
  rw [orderedMass_one_eq_weightedMark]
  exact hv (one_le_normCeiling K _) hcut P (fun _ => (realMass P)⁻¹)
    (dyadic_prime A.T A.bounds _) (dyadic_injOn A.T A.inj A.bounds _)
    (A.range_ceiling htu) (fun _ _ => (inv_pos.mpr hp).le) (fun _ _ => hcap) hsum

set_option maxHeartbeats 1300000 in
theorem BallSupply.start_product (e : Coordinates K) {L ρ : ℝ}
    (hL : 1 < L) (hρ : 0 < ρ)
    {H : ℕ → ℕ} {X : ℕ → ℝ} (hh : Tendsto H atTop atTop)
    (hx : Tendsto X atTop atTop) (hs : Subpower H X) :
    ∃ C : ℕ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
    ∃ D₀ N : ℕ, 1 < D₀ ∧ ∀ᶠ j in atTop,
    ∀ Z : Finset (𝓞 K), Z ⊆ annulus K L (X j) → SeparatedCentres Z (C * H j) →
    δ * X j ^ dK ≤ (H j : ℝ)^dK * Z.card →
    ∀ T : Set Test, ∀ w : ↥Z → AdmissibleTests T,
      (∀ y : ↥Z, ρ ≤ testCorrelation e (H j) y.val (w y).val) →
    ∃ F : Test, (∀ n, ‖F n‖ ≤ 1) ∧ (∀ n ∉ annulus K (2 * L) (X j), F n = 0) ∧
      LocalPieces e T (H j) F ∧
      ∀ D t u : ℕ, D₀ ≤ D → N ≤ t → t ≤ u → normCeiling K (D*u)^4 ≤ X j →
      ρ * δ / (4 * L^dK) ≤ totalPair (dyadicRange A.T D t) (dyadicRange A.T D u) 1 F := by
  obtain ⟨C,hC,hpack⟩ := separated_harmonic_packing e hL hh hx hs hρ
  have hL' := zero_lt_one.trans hL
  have h₂ : 1 < 2 * L := by linarith
  obtain ⟨B,hB,hbound⟩ := annulus_harmonic_bound e h₂
  refine ⟨C,hC,?_⟩
  intro δ hδ
  let v := ρ * δ / (4 * L^dK)
  let ε := min 1 (v / (2*B+1))
  have hv : 0 < v := by unfold v; positivity
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : 2 * ε * B + ε^2 ≤ v := by
    have h' : ε * (2*B+1) ≤ v :=
      (le_div_iff₀ (by positivity : 0 < 2*B+1)).mp (min_le_right _ _)
    have h'' : ε^2 ≤ ε := by
      rw [sq]
      exact mul_le_of_le_one_right hε.le (min_le_left _ _)
    linarith only [h',h'']
  obtain ⟨D₀,N,hD₀,hvar⟩ := A.range_variance e h₂ hε
  refine ⟨D₀,N,hD₀,?_⟩
  filter_upwards [hpack,hx.eventually hbound,hx.eventually hvar,
    hx.eventually (eventually_gt_atTop 0)] with j hj hb hvar' hX
  intro Z hZ hsep hden T w hw
  obtain ⟨c,F,hc,hf,hout,_,hlocal,hpair⟩ := hj Z hZ hsep T w hw
  refine ⟨F,hf,hout,?_,?_⟩
  · intro r hr z
    rcases hlocal r hr z with h|⟨y,hy⟩
    · exact Or.inl h
    · exact Or.inr ⟨y.val,c y,w y,hc y,hy⟩
  intro D t u hD ht htu hceil
  have hm := attach_marks _ _ _ F hf hB.le hε.le hb
    (hvar' D t u hD ht htu hceil) (hvar' D u u hD (ht.trans htu) le_rfl hceil)
  let a := (harmonic (annulus K (2*L) (X j)) (fun n => (weight .liouville n : ℂ)) F).re
  have ha : 2*v ≤ a := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (L * X j)^dK)
    rw [mul_comm a]
    refine le_trans ?_ hpair
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hden (half_pos hρ).le)
    apply le_of_eq
    unfold v
    rw [mul_pow]
    field_simp <;> ring
  rw [totalPair_eq _ _ _ _ _ hout]
  refine le_trans ?_ hm
  change v ≤ a - (2 * ε * B + ε^2)
  linarith only [ha,hsmall]

end SarnakK.Hecke
