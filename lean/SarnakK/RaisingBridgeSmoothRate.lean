module

public import SarnakK.RaisingBridgeSmoothDecay
public import SarnakK.RaisingBridgeStripBump
public import SarnakK.RaisingBridgeQuantitative

/-!
# Quantitative transfer from a smooth second mark

The chosen bump may depend on the large prime index, with its
transition width specified by stripBump_radii. The concentration
bound for the whole ball is effective in the required accuracy.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

def TowerSmoothMarkedDecay (A : BallSupply K) (e : Coordinates K)
    (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ a : ℕ, 0 < a → ∃ b : ℕ, 1 < b ∧ ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L : ℝ, 1 < L → ∀ k : ℕ → ℕ, TowerBound k →
    ∀ ε : ℕ → ℝ, (∀ m, 0 < ε m) → RealTowerBound (fun m => (ε m)⁻¹) →
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ m : ℕ, ∀ X : ℝ, (T m : ℝ) ≤ X →
    ∀ i u H : ℕ, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
        SlideBound e S (k m) (level P (smoothMark A (stripBump A u) u) J) L X H (ε m)

variable {A : BallSupply K} {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

theorem shell_accuracy {u d : ℕ} {C M L ε : ℝ} (he : 0 < ε)
    (h : 4*C*M*(2*L)^d * ε⁻¹ ≤ (u:ℝ)) :
    2*(C/((u:ℝ)+1)^2)*M*(2*L)^d ≤ ε/2 := by
  have hu : (u:ℝ) ≤ ((u:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) u]
  rw [← div_eq_mul_inv,div_le_iff₀ he] at h
  have ht := h.trans (mul_le_mul_of_nonneg_right hu he.le)
  calc
    _ = (4*C*M*(2*L)^d / ((u:ℝ)+1)^2) / 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (ht.trans_eq (mul_comm _ _))) (by norm_num)

set_option maxHeartbeats 1300000 in
theorem TowerSmoothMarkedDecay.full (h : TowerSmoothMarkedDecay A e S) (ha : ThinBall A)
    (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1) : TowerMarkedDecay A e S := by
  intro a h₀
  obtain ⟨b,hb,hmark⟩ := h a h₀
  refine ⟨b,hb,?_⟩
  intro B hB J hJ L hL k hk ε he be
  have hl := zero_lt_one.trans hL
  obtain ⟨M,_,hroom⟩ := mark_room e hL B J
  obtain ⟨R,hR⟩ := eventually_atTop.1 hroom
  obtain ⟨R₀,hR₀⟩ := exists_nat_gt R
  obtain ⟨C,hC,hh⟩ := ha.smooth
  obtain ⟨U,hU⟩ := eventually_atTop.1 hh
  obtain ⟨T,hT,hg⟩ := hmark B hB J hJ L hL k hk (fun m => ε m/2)
    (fun m => half_pos (he m)) be.inv_half
  obtain ⟨V,hV,hv⟩ := (RealTowerBound.const (4*C*M*(2*L)^dK)).mul be
    (fun m => (inv_pos.mpr (he m)).le)
  have hbound := ((hV.add (TowerBound.const U)).add (TowerBound.const 1)).exp.exp
  refine ⟨_,(hT.add (TowerBound.const R₀)).add hbound,?_⟩
  intro m X hX i u H hwin hradius P hp hm
  have h₁ : (T m:ℝ) ≤ X :=
    (Nat.cast_le.mpr ((Nat.le_add_right (T m) R₀).trans (Nat.le_add_right _ _))).trans hX
  have h₂ : (R₀:ℝ) ≤ X :=
    (Nat.cast_le.mpr ((Nat.le_add_left R₀ (T m)).trans (Nat.le_add_right _ _))).trans hX
  have h₃ : ((2^(2^(V m+U+1):ℕ):ℕ):ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hX
  have hle := hwin.large_index hb h₃
  obtain ⟨hs,hr⟩ := hU u (by omega)
  obtain ⟨hx,hx',hgeom⟩ := hR X (hR₀.le.trans h₂)
  obtain ⟨hsite,hbot⟩ := hgeom hwin
  exact smooth_slide hu hl hx (by positivity) (hwin.separated hb hx') hp hm hs hr hsite hbot
    (shell_accuracy (he m) ((hv m).trans (Nat.cast_le.mpr (by omega))))
    (hg m X h₁ i u H hwin hradius P hp hm)

theorem CutModel.tower_top_of_smooth (model : CutModel e S) (ha : ThinBall A)
    (hs : TowerSmoothMarkedDecay A e S) : TowerTopCells A e S :=
  model.tower_top_of_marked (hs.full ha model.unit)

end SarnakK.PrimeTransfer
