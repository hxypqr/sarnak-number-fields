module

public import SarnakK.CharBridgeFamily
public import SarnakK.CharBridgeFamilyRadial

/-! # Polynomial translation bounds on the angular quotient -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open scoped Pointwise

namespace ProfileFamily
variable {W : ℕ → C(mixedEmbedding.mixedSpace K,ℂ)} {S : Set (mixedEmbedding.mixedSpace K)}
    (h : ProfileFamily W S)
open CompactFourier
private theorem zero_difference (a : AngQuot K) (k : ℕ) :
    (difference a)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    apply ContinuousMap.ext
    intro z
    simp [difference_apply]

include h

set_option maxHeartbeats 1000000 in
theorem difference_bound {C : ℝ} (hC : 1 ≤ C)
    {R : ℝ} (hs : ∀ z ∈ S, mixedEmbedding.norm z ≤ R)
    (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ m : ℕ, ∀ u : ℕ, ∀ τ : ↥(normOne K) →ₜ* Circle,
      (∀ u : ↥(normOne K), ‖((τ⁻¹) u : ℂ) - 1‖ ≤ C * ‖u.val.val - 1‖) →
      ∀ t : ℝ, 0 < t → ∀ n : ℕ, ∀ y ∈ angBall K n,
      ‖(difference y)^[k] (radialProfile τ (W u) (h.compact_test u) t)‖ ≤ (L*((u:ℝ)+1)^m) / (1 + (n : ℝ)) ^ k := by
  obtain ⟨A,hA,hrep⟩ := angular_representatives K
  obtain ⟨E,hE⟩ := h.window hA k
  obtain ⟨B,hB,hx⟩ := orbit_unit_bound hA E
  have hC' := zero_lt_one.trans_le hC
  let b := max 1 (R ^ (Module.finrank ℚ K : ℝ)⁻¹ * B)
  have hb : 0 ≤ b := zero_le_one.trans (le_max_left _ _)
  have hf : PolySmooth (fun u => orbitWeight (W u)) :=
    (PolySmooth.fixed contDiff_fst).mul (h.smooth.comp_fixed contDiff_snd)
  obtain ⟨D,hD,m,hd⟩ := hf.mulStep_bound hb k
  refine ⟨(E.card : ℝ) * (D * C ^ k),by positivity,m,?_⟩
  intro u τ hphase t ht n y hy
  by_cases htR : t ≤ R
  swap
  · rw [radialProfile_zero_of_gt (W u) (h.compact_test u) (fun z hz => hs z (h.support u z hz)) τ (lt_of_not_ge htR),
      zero_difference,norm_zero]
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
      radialProfile τ (W u) (h.compact_test u) t (q a ^ j * q x) =
        ∑ e ∈ E, orbitWeight (W u) (orbitMultiplier τ a ^ j * v e) := by
    rw [← map_pow,← map_mul]
    refine (hE u x hax a ha' j hj t ht τ).trans ?_
    exact Finset.sum_congr rfl fun e _ => orbit_identity (W u) τ t a x e j
  rw [orbit_difference (q a) (radialProfile τ (W u) (h.compact_test u) t) (q x)
    (orbitMultiplier τ a) v (orbitWeight (W u)) E k htower]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ E, (D*((u:ℝ)+1)^m) * (C * (1 / (1 + (n : ℝ)))) ^ k := by
      apply Finset.sum_le_sum
      intro e he
      have hv : ‖v e‖ ≤ b := orbitStart_bound τ ht htR _ (hx x hax e he)
      exact (hd u _ _ ha₂ hv).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _)
          (hac.trans (mul_le_mul_of_nonneg_left ha.le hC'.le)) k) (by positivity))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_pow C,div_pow,one_pow]; ring

end ProfileFamily
end SarnakK.Hecke