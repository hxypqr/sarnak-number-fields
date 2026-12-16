module

public import SarnakK.OrbitDifference
public import SarnakK.OrbitModel
public import SarnakK.PhaseLipschitz

/-!
# Uniform translation bounds for a fixed smooth weight and angular twist

The constant is allowed to depend on the character. This result does
not assert uniformity as the modulus or an extra oscillatory parameter
varies.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.Frequency SarnakK.CompactFourier
open scoped Classical ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

theorem radialProfile_zero_of_gt (W : C(V, ℂ)) (hW : HasCompactSupport W)
    {R : ℝ} (h : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ≤ R)
    (τ : ↥(normOne K) →ₜ* Circle) {t : ℝ} (ht : R < t) :
    radialProfile τ W hW t = 0 := by
  unfold radialProfile
  split
  next hp =>
    have hz (u : ↥(normOne K)) : radialSlice W t u = 0 := by
      rw [radialSlice_apply]
      by_contra hu
      have hs := h _ hu
      rw [radialSlice_norm hp.le u] at hs
      exact ht.not_ge hs
    apply ContinuousMap.ext
    intro a
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (normUnits K).range a
    change (∑' e : (𝓞 K)ˣ, wave τ⁻¹ (u * normUnits K e) *
      radialSlice W t (u * normUnits K e)) = 0
    simp [hz]
  next => rfl

private theorem iter_difference_zero (a : AngQuot K) (k : ℕ) :
    (difference a)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    apply ContinuousMap.ext
    intro z
    simp [difference_apply]

set_option maxHeartbeats 1000000 in
theorem profile_difference_bound {C : ℝ} (hC : 1 ≤ C)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ : ↥(normOne K) →ₜ* Circle,
      (∀ u : ↥(normOne K), ‖((τ⁻¹) u : ℂ) - 1‖ ≤ C * ‖u.val.val - 1‖) →
      ∀ t : ℝ, 0 < t → ∀ n : ℕ, ∀ y ∈ angBall K n,
      ‖(difference y)^[k] (radialProfile τ W hW t)‖ ≤ L / (1 + (n : ℝ)) ^ k := by
  obtain ⟨A,hA,hrep⟩ := angular_representatives K
  obtain ⟨E,hE⟩ := orbit_window W hW hr (fun z hz => (hs z hz).1) hA k
  obtain ⟨B,hB,hx⟩ := orbit_unit_bound hA E
  have hC' := zero_lt_one.trans_le hC
  let b := max 1 (R ^ (Module.finrank ℚ K : ℝ)⁻¹ * B)
  have hb : 0 ≤ b := zero_le_one.trans (le_max_left _ _)
  have hf : ContDiff ℝ ∞ (orbitWeight W) := contDiff_fst.mul (hw.comp contDiff_snd)
  obtain ⟨D,hD,hd⟩ := mulStep_bound (orbitWeight W) hf hb k
  refine ⟨(E.card : ℝ) * (D * C ^ k),by positivity,?_⟩
  intro τ hphase t ht n y hy
  by_cases htR : t ≤ R
  swap
  · rw [radialProfile_zero_of_gt W hW (fun z hz => (hs z hz).2) τ (lt_of_not_ge htR),
      iter_difference_zero,norm_zero]
    positivity
  let q := QuotientGroup.mk' (normUnits K).range
  obtain ⟨a,ha,rfl⟩ := hy
  change ‖a.val.val - 1‖ < 1 / (1 + (n : ℝ)) at ha
  have ha' : ‖a.val.val - 1‖ ≤ 1 :=
    ha.le.trans (div_le_self zero_le_one (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  obtain ⟨ha₂,hac⟩ := orbitMultiplier_bound τ hC hphase a ha'
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  obtain ⟨x,hax,rfl⟩ := hrep z
  let v (e : (𝓞 K)ˣ) := orbitStart τ t (x * normUnits K e)
  have htower (j : ℕ) (hj : j ≤ k) :
      radialProfile τ W hW t (q a ^ j * q x) =
        ∑ e ∈ E, orbitWeight W (orbitMultiplier τ a ^ j * v e) := by
    rw [← map_pow,← map_mul]
    refine (hE x hax a ha' j hj t ht τ).trans ?_
    exact Finset.sum_congr rfl fun e _ => orbit_identity W τ t a x e j
  rw [orbit_difference (q a) (radialProfile τ W hW t) (q x)
    (orbitMultiplier τ a) v (orbitWeight W) E k htower]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ E, D * (C * (1 / (1 + (n : ℝ)))) ^ k := by
      apply Finset.sum_le_sum
      intro e he
      have hv : ‖v e‖ ≤ b := orbitStart_bound τ ht htR _ (hx x hax e he)
      exact (hd _ _ ha₂ hv).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _)
          (hac.trans (mul_le_mul_of_nonneg_left ha.le hC'.le)) k) hD)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_pow C,div_pow,one_pow]; ring

theorem uniform_translation {C : ℝ} (hC : 1 ≤ C)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ : ↥(normOne K) →ₜ* Circle,
      (∀ u : ↥(normOne K), ‖((τ⁻¹) u : ℂ) - 1‖ ≤ C * ‖u.val.val - 1‖) →
      translationBound (radialProfile τ W hW) k L := by
  obtain ⟨M,hM,hm⟩ := profile_difference_bound hC W hW hw hr hs 0
  obtain ⟨L,hL,hl⟩ := profile_difference_bound hC W hW hw hr hs k
  refine ⟨max M L,le_max_of_le_left hM,fun τ hphase t ht => ⟨?_,?_⟩⟩
  · have h := hm τ hphase t ht 0 1 (one_mem_angBall K 0)
    have hub : ‖radialProfile τ W hW t‖ ≤ M := by simpa only [Function.iterate_zero_apply, pow_zero, div_one] using h
    exact hub.trans (le_max_left M L)
  · intro n y hy
    exact (hl τ hphase t ht n y hy).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

theorem profile_translation (τ : ↥(normOne K) →ₜ* Circle)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ translationBound (radialProfile τ W hW) k L := by
  obtain ⟨C,hC,hphase⟩ := phase_lipschitz (τ⁻¹)
  obtain ⟨L,hL,h⟩ := uniform_translation hC W hW hw hr hs k
  exact ⟨L,hL,h τ hphase⟩

end SarnakK.Hecke
