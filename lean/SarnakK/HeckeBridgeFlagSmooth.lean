module

public import SarnakK.HeckeBridgeFlagEstimates
public import SarnakK.HeckeBridgePivotBound

/-!
# Explicit bounds for undoing the smooth affine normalization
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

def rangeCost (z s k Q : ℕ) :=
  k + smoothRange s z k (MarkWave.conjugateCost k s k) Q

def scaleCost (z s k Q C u D : ℕ) :=
  boxNat s z ((1+(2*C+u))*D) * reach k s (rangeCost z s k Q)

theorem scaleCost_tower {s k Q C u D : ℕ → ℕ} (z : ℕ) (hs : TowerBound s)
    (hk : TowerBound k) (hQ : TowerBound Q) (hC : TowerBound C) (hu : TowerBound u)
    (hD : TowerBound D) :
    TowerBound (fun m => scaleCost z (s m) (k m) (Q m) (C m) (u m) (D m)) := by
  have hr := hk.add (smoothRange_tower z hs hk (conjugate_tower hk hs hk) hQ)
  exact (boxNat_tower hs (TowerBound.const z)
    (((TowerBound.const 1).add (((TowerBound.const 2).mul hC).add hu)).mul hD)).mul
      (reach_tower hk hs hr)

theorem Arithmetic.product (ha : F.Arithmetic) {r : ℕ} (hr : 1 ≤ r)
    {x y : G} (hx : ‖X x‖ ≤ r) (hy : ‖X y‖ ≤ r) :
    ‖X (x*y)‖ ≤ reach k s r := by
  simpa only [reach,Nat.cast_mul,Nat.cast_pow] using
    ha.law.product F.card (show 1 ≤ (r:ℝ) by exact_mod_cast hr) hx hy

variable [IsIsometricSMul Gᵐᵒᵖ G] {C q : ℕ} {a b : 𝓞 K}

theorem Arithmetic.rescale_smooth (ha : F.Arithmetic)
    (hl : smoothThreshold s dK k (MarkWave.conjugateCost k s k) Q ≤ L)
    (hh : h ≤ D*L) (hq : 0 < q)
    (hb : ‖rawTime e b‖ ≤ (2*(C:ℝ)+u)*h)
    {x : G} (hx : ‖X x‖ ≤ k)
    (hg : g ∈ S.paths) (hs : PositiveSmooth e L Q g) (h0 : g 0 = 1)
    (hE : E ∈ S.paths) (he : ∀ t, E (b+(q:𝓞 K)*t) = x*g t) :
    GridValues e X h (scaleCost dK s k Q C u D) E := by
  let r := rangeCost dK s k Q
  let w := (1+(2*C+u))*D
  have h₁ : k ≤ r := Nat.le_add_right _ _
  have h₂ : smoothRange s dK k (MarkWave.conjugateCost k s k) Q ≤ r := Nat.le_add_left _ _
  have hsmall (t : 𝓞 K) (ht : PositiveBox e L t) : ‖X (E (b+(q:𝓞 K)*t))‖ ≤ reach k s r := by
    rw [he]
    exact ha.product (ha.pos.trans_le h₁) (hx.trans (Nat.cast_le.mpr h₁))
      (((ha.smooth hg hs h0 hl).grid t ht).trans (Nat.cast_le.mpr h₂))
  intro t ht
  have ht' : ‖unscale e b (Nat.cast_ne_zero.mpr hq.ne' : (q:𝓞 K) ≠ 0) t‖ ≤ (w:ℝ)*L := by
    simpa only [w,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
      enlarged_box hq (show (h:ℝ) ≤ D*L by exact_mod_cast hh) hb ht.raw (by positivity)
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr (fun j => ?_)
  rw [Real.norm_eq_abs,scaleCost,Nat.cast_mul,box_cast]
  have hs' : s+1 ≤ L := by have := (threshold_large hl).1; omega
  exact unscale_value _ (extends_real (F.profile hE j)) hs' (Nat.cast_nonneg w)
    (fun y hy => by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ j).trans (hsmall y hy)) ht'

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
