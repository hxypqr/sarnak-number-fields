module

public import SarnakK.MixedKKaiCoarse

/-!
# Order one via the order-two estimate
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


def halfVolume (d m : ℕ) := volume.real (cubeBody d m) / 2

theorem halfVolume_pos (d m : ℕ) : 0 < halfVolume d m :=
  half_pos (cubeBody_volume_pos d m)

theorem cubes_lower (e : Coordinates K) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, halfVolume dK m * (N:ℝ)^(dK*(m+1)) ≤
      (cubesIn (centredBox e N) m).card := by
  have h : halfVolume dK m < volume.real (cubeBody dK m) := half_lt_self (cubeBody_volume_pos _ _)
  filter_upwards [(tendsto_order.mp (centred_count_nat e m)).1 _ h,eventually_gt_atTop 0]
    with N hN hn
  exact ((lt_div_iff₀ (by positivity)).mp hN).le

theorem order_one (e : Coordinates K) :
    ∃ W : ℝ, 0 < W ∧ ∀ᶠ N : ℕ in atTop, ∀ f : 𝓞 K → ℝ,
      boxUniformity (centredBox e N) 1 f ≤ W * boxUniformity (centredBox e N) 2 f := by
  let V := halfVolume dK 1
  have hv : 0 < V := halfVolume_pos _ _
  let W := (6:ℝ)^(dK*2)/V
  have hw : 0 < W := by unfold W; positivity
  refine ⟨W+1,by positivity,?_⟩
  filter_upwards [cubes_lower e 1,eventually_gt_atTop 0] with N hN h f
  let B := centredBox e N
  let R := 2*classScale (N:ℝ)
  have hr : 1 ≤ ⌊(N:ℝ)⌋₊ := by rw [Nat.floor_natCast]; exact h
  have hp : 0 < R := by unfold R classScale; omega
  let : Fintype (ModRing K R) := @Fintype.ofFinite _ (modRing_finite K hp)
  let F := extendZero B (reduceMod K R).toAddMonoidHom (fun x => (f x : ℂ))
  let U := boxUniformity B 2 f
  have hu : 0 ≤ U := boxUniformity_nonneg _ (by decide) _
  have h₀ : gowersPower 0 F ≤ U^2 := by
    refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (sq_nonneg U)
      ((gowersPower_sq_le 0 F).trans ?_)
    rw [← pow_mul]
    exact gowersPower_extendZero_le_boxUniformity (centered_embedding e N hr) 1 f
  have hc : 0 < ((cubesIn B 1).card:ℝ) :=
    (show 0 < V*(N:ℝ)^(dK*2) by positivity).trans_le hN
  have hh : (Fintype.card (ModRing K R):ℝ)^2 ≤ W * (cubesIn B 1).card := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hN hw.le)
    rw [card_modRing,Nat.cast_pow,← pow_mul]
    have hR : (R:ℝ) = 6*N := by
      unfold R
      rw [classScale,Nat.floor_natCast]
      push_cast
      ring
    rw [hR,mul_pow]
    change _ ≤ (6:ℝ)^(dK*2)/V * (V*(N:ℝ)^(dK*2))
    field_simp
    exact le_rfl
  have ht : boxRaw B 1 f ≤ U^2 * (Fintype.card (ModRing K R):ℝ)^2 := by
    unfold F at h₀
    rw [gowersPower_extendZero_eq (centered_embedding e N hr)] at h₀
    exact (div_le_iff₀ (by positivity)).mp h₀
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity : 0 ≤ (W+1)*U)
  rw [show (2:ℕ) = 2^1 by decide,boxUniformity_pow _ (by decide : 0 < 1),pow_one,
    div_le_iff₀ hc,mul_pow,mul_comm ((W+1)^2),mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_right (by nlinarith : W ≤ (W+1)^2) hc.le)) (sq_nonneg _))

end SarnakK.PrimeClasses.Kai
