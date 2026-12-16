module

public import SarnakK.AnnulusMarkSquare

/-!
# Lowering a separated test with two concrete prime families

The frequency assumptions on the marks are replaced by distinct
ideals, a norm cutoff, a lower bound for reciprocal mass and a cap
on normalized coefficients. All thresholds precede the prime lists.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Filter NumberField
open scoped NumberField Classical

variable {K ι : Type} [Field K] [NumberField K]

set_option maxHeartbeats 800000 in
theorem small_mark_transfer (e : Coordinates K) {L : ℝ} (hL : 1 < L)
    {H : ℕ → ℕ} {X : ℕ → ℝ} (hh : Tendsto H atTop atTop)
    (hx : Tendsto X atTop atTop) (hs : Subpower H X) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℕ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ j in atTop,
      ∀ {M : ℝ}, 1 ≤ M → M ^ 2 ≤ c₀ * X j →
      ∀ A : Finset (𝓞 K), A ⊆ annulus K L (X j) → SeparatedCentres A (C * H j) →
      ∀ T : Set (𝓞 K → ℂ), ∀ w : ↥A → AdmissibleTests T,
      (∀ y : ↥A, ρ ≤ testCorrelation e (H j) y.val (w y).val) →
      ∀ (I : Finset ι) (P : ι → Finset (𝓞 K)), I.Nonempty → (∀ i ∈ I, (P i).Nonempty) →
      Set.PairwiseDisjoint (↑I) P → (∀ p ∈ I.biUnion P, Prime (Ideal.span {p})) →
      ∀ (Q : Finset (𝓞 K)) (a : 𝓞 K → ℝ), (∀ q ∈ Q, Prime (Ideal.span {q})) →
      (∀ p ∈ I.biUnion P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p}) →
      Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑(I.biUnion P) →
      Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑Q →
      (∀ p ∈ I.biUnion P, ‖normN p‖ ≤ M) → (∀ p ∈ Q, ‖normN p‖ ≤ M) →
      c₀⁻¹ ≤ realMass (I.biUnion P) → (∀ p ∈ Q, 0 ≤ a p) → (∀ p ∈ Q, a p ≤ c₀) →
      (∑ p ∈ Q, a p / ‖normN p‖ = 1) →
      ∃ i ∈ I, ∃ (c : ↥A → ℂ) (F : 𝓞 K → ℂ), (∀ y, ‖c y‖ = 1) ∧
        (∀ n, ‖F n‖ ≤ 1) ∧ (∀ n ∉ annulus K (2 * L) (X j), F n = 0) ∧
        (∀ r ≤ H j, ∀ z : 𝓞 K, (∀ t ∈ cube e r, F (z+t) = 0) ∨
          ∃ y : ↥A, ∀ t ∈ cube e r, F (z+t) =
            if z+t-y.val ∈ cube e (H j) then c y * (w y).val (z+t-y.val) else 0) ∧
        (∀ n, ‖lower (P i) F n‖ ≤ 1) ∧
        (∀ n, (∀ p ∈ P i, p*n ∉ annulus K (2 * L) (X j)) → lower (P i) F n = 0) ∧
        ρ / 2 * ((H j : ℝ) ^ Module.finrank ℚ K * A.card) ≤
          (L * X j) ^ Module.finrank ℚ K *
            ((harmonic (preimages (P i) (annulus K (2 * L) (X j)))
              (level (P i) (weightedMark Q a) 0) (lower (P i) F)).re +
              (2 * ε * B + ε ^ 2)) := by
  obtain ⟨B,hB,C,hC,h⟩ := marked_lower_of_separated (ι := ι) e hL hh hx hs hρ
  refine ⟨B,hB,C,hC,fun ε hε => ?_⟩
  obtain ⟨c₀,hc₀,he⟩ := annulus_mark_square e (L := 2 * L) (by linarith) hε
  refine ⟨c₀,hc₀,?_⟩
  filter_upwards [h,hx.eventually he] with j hj hv
  intro M hM hm A hA hsep T w hw I P hI hne hd hp Q a hQ hdisj hi hi' hu hu' hmass ha hcap hn
  refine hj A hA hsep T w hw I P hI hne hd hp Q a hQ hdisj ε hε.le ?_
    (hv hM hm Q a hQ hi' hu' ha hcap hn)
  let S := I.biUnion P
  have hpos : 0 < realMass S := (inv_pos.mpr hc₀).trans_le hmass
  have hle : (realMass S)⁻¹ ≤ c₀ := by
    have haux := one_div_le_one_div_of_le (inv_pos.mpr hc₀) hmass
    simpa only [one_div,inv_inv] using haux
  have hharm : ∑ p ∈ S, (realMass S)⁻¹ / ‖normN p‖ = 1 := by
    calc
      _ = (realMass S)⁻¹ * (∑ p ∈ S, 1 / ‖normN p‖) := by
        rw [Finset.mul_sum]
        simp only [← mul_div_assoc, mul_one]
      _ = _ := inv_mul_cancel₀ hpos.ne'
  rw [orderedMass_one_eq_weightedMark]
  exact hv hM hm S (fun _ => (realMass S)⁻¹) hp hi hu
    (fun _ _ => (inv_pos.mpr hpos).le) (fun _ _ => hle) hharm

end SarnakK.PrimeTransfer
