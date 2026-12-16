module

public import SarnakK.HeckeBridgeFlagRescale

/-!
# Lipschitz control after extension to the entire upper cube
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

def extensionRadius (z s C W : ℕ) := 1 + boxNat s z (2*C) * W
def extensionLip (z s k C W : ℕ) :=
  1 + shiftCost k s (extensionRadius z s C W) * (1+lipNat s z (2*C)*W*C)

theorem extensionLip_tower {s k C W : ℕ → ℕ} (z : ℕ) (hs : TowerBound s)
    (hk : TowerBound k) (hC : TowerBound C) (hW : TowerBound W) :
    TowerBound (fun m => extensionLip z (s m) (k m) (C m) (W m)) := by
  have h₁ := TowerBound.const 1
  have h₂ := (TowerBound.const 2).mul hC
  have hr := h₁.add ((boxNat_tower hs (TowerBound.const z) h₂).mul hW)
  exact h₁.add ((shiftCost_tower hk hs hr).mul
    (h₁.add (((lipNat_tower hs (TowerBound.const z) h₂).mul hW).mul hC)))

variable {C W : ℕ} {a : ↥P} {r : PrimeAlphabet P a}

theorem extend_coord (F : Flag e S d k s)
    (hn : 0 < n) (hh : s+1 ≤ h) (hc : InverseAt e n P C) (he : E ∈ S.paths)
    (hv : GridValues e F.space.coord h W (fun t => E (site (origin e (n*h) P a r) a.val t)))
    (x : ↥(cube e (n*h))) :
    ‖F.space.coord (E x.val)‖ ≤ extensionRadius dK s C W := by
  obtain ⟨hp,hi⟩ := hc a
  have hb := origin_mem e P a r (Nat.mul_pos hn (show 0 < h by omega))
  have hx := unscale_bound hp hn (Nat.cast_nonneg _) hi hb x.property
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr (fun j => ?_)
  rw [Real.norm_eq_abs,extensionRadius,Nat.cast_add,Nat.cast_one,Nat.cast_mul,box_cast,
    Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact unscale_value hp (extends_real (F.profile he j)) hh (by positivity)
    (fun t ht => by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ j).trans (hv t ht)) hx

theorem extend_difference (F : Flag e S d k s)
    (hn : 0 < n) (hh : s+1 ≤ h) (hc : InverseAt e n P C) (he : E ∈ S.paths)
    (hv : GridValues e F.space.coord h W (fun t => E (site (origin e (n*h) P a r) a.val t)))
    (x y : ↥(cube e (n*h))) :
    ‖F.space.coord (E x.val)-F.space.coord (E y.val)‖ ≤
      ((lipNat s dK (2*C)*W*C:ℕ):ℝ) * ‖pt e (n*h:ℕ) x.val - pt e (n*h:ℕ) y.val‖ := by
  obtain ⟨hp,hi⟩ := hc a
  have hh' : 0 < h := by omega
  have hb := origin_mem e P a r (Nat.mul_pos hn hh')
  have hx := unscale_bound hp hn (Nat.cast_nonneg _) hi hb x.property
  have hy := unscale_bound hp hn (Nat.cast_nonneg _) hi hb y.property
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j => ?_)
  rw [Pi.sub_apply,Real.norm_eq_abs,Nat.cast_mul,Nat.cast_mul,mul_assoc _ (C:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (unscale_distance (b := origin e (n*h) P a r) hp hn hh' hi _ _) (by positivity))
  rw [lip_cast,Nat.cast_mul,Nat.cast_ofNat]
  exact unscale_lip hp (extends_real (F.profile he j)) hh (by positivity)
    (fun t ht => by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ j).trans (hv t ht)) hx hy

variable [IsIsometricSMul Gᵐᵒᵖ G] [PseudoMetricSpace H] {ι : H →* G}

theorem Arithmetic.smooth_left (ha : F.Arithmetic)
    (hn : 0 < n) (hh : s+1 ≤ h) (hc : InverseAt e n P C) (he : E ∈ S.paths)
    (hv : GridValues e X h W (fun t => E (site (origin e (n*h) P a r) a.val t)))
    (hi : ∀ x y, dist (ι x) (ι y) = dist x y)
    (hl : extensionLip dK s k C W ≤ L) :
    SmoothLeft e (n*h) L E ι := by
  let R := extensionRadius dK s C W
  let T := lipNat s dK (2*C)*W*C
  have hr : 1 ≤ R := Nat.le_add_right _ _
  have h₁ : shiftCost k s R * (1+T) ≤ L := (Nat.le_add_left _ _).trans hl
  have h₂ : shiftCost k s R ≤ L := (Nat.le_mul_of_pos_right _ (by positivity)).trans h₁
  have bound := F.extend_coord hn hh hc he hv
  refine ⟨?_,?_,?_⟩
  · intro x y
    refine (ha.dist_le hr (bound x) (bound y)).trans ?_
    refine (mul_le_mul_of_nonneg_left (F.extend_difference hn hh hc he hv x y)
      (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_add_left T 1)).trans h₁
  · intro x y z
    exact (ha.translate hr (bound x) y z).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) dist_nonneg)
  intro x y
  rw [hi]
  have h₃ : 1 ≤ L := (Nat.le_add_right _ _).trans hl
  exact le_mul_of_one_le_left dist_nonneg (by exact_mod_cast h₃)

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
