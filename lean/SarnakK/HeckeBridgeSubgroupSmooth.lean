module

public import SarnakK.HeckeBridgeGlobalSmooth
public import SarnakK.MarkWaveSubgroupModel

/-!
# Uniform smooth cost of lifting a subgroup discrepancy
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

namespace SubgroupModel
open Transport
variable {b C W Z r z : ℕ} (y : SubgroupModel F b)
local notation "Y" => y.V.space.coord


def inputRange (b s Z : ℕ) := 1 + reach b s (1+Z)
def mergedRange (k s b W Z : ℕ) := reach k s (1+W+reach b s (inputRange b s Z))

def embeddingLip (l k s b C W Z : ℕ) :=
  extensionLip l s k C (mergedRange k s b W Z)

theorem embeddingLip_tower {s k b C W Z : ℕ → ℕ} (l : ℕ)
    (hs : TowerBound s) (hk : TowerBound k) (hb : TowerBound b)
    (hC : TowerBound C) (hW : TowerBound W) (hZ : TowerBound Z) :
    TowerBound (fun n => embeddingLip l (k n) (s n) (b n) (C n) (W n) (Z n)) := by
  have h₁ := TowerBound.const 1
  have hi := h₁.add (reach_tower hb hs (h₁.add hZ))
  exact extensionLip_tower l hs hk hC
    (reach_tower hk hs ((h₁.add hW).add (reach_tower hb hs hi)))

theorem mapped {x : y.H} (hr : 1 ≤ r) (hx : ‖Y x‖ ≤ r) :
    ‖X (y.ι x)‖ ≤ reach b s r := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr (fun j => ?_)
  obtain ⟨p,hp,he⟩ := y.graded_ι j
  rw [he,reach,Nat.cast_mul,Nat.cast_pow]
  exact polynomial_size hp (y.V.card.trans (Nat.le_add_right _ _)) (by exact_mod_cast hr) hx

theorem merged (ha : F.Arithmetic) {x : G} {v : y.H}
    (hx : ‖X x‖ ≤ W) (hv : ‖Y v‖ ≤ Z) :
    ‖X (x*y.ι (v⁻¹))‖ ≤ mergedRange k s b W Z := by
  have h₁ : 1 ≤ 1+Z := Nat.le_add_right _ _
  have h₂ : ‖Y (v⁻¹)‖ ≤ (inputRange b s Z:ℝ) :=
    (y.arithmetic.inv_box h₁ (hv.trans (Nat.cast_le.mpr (Nat.le_add_left _ _)))).trans
      (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have h₃ := y.mapped (Nat.le_add_right 1 _ : 1 ≤ inputRange b s Z) h₂
  exact ha.product (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (hx.trans (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))))
    (h₃.trans (Nat.cast_le.mpr (Nat.le_add_left _ _)))

variable [IsIsometricSMul Gᵐᵒᵖ G]

theorem smooth_extension (ha : F.Arithmetic)
    (hc : InverseAt e (2^i) P C) (hh : s+1 ≤ h)
    (hl : embeddingLip dK k s b C W Z ≤ L)
    {d : ↥P} {r : PrimeAlphabet P d} {ε : 𝓞 K → G} {v : 𝓞 K → y.H}
    (he : E ∈ S.paths) (hε : GridValues e X h W ε) (hv : GridValues e Y h Z v)
    (ht : ∀ t, E (site (origin e (2^i*h) P d r) d.val t) = left y.ι (ε t) ((v⁻¹) t)) :
    SmoothLeft e (2^i*h) L E y.ι := by
  refine ha.smooth_left (W := mergedRange k s b W Z) (a := d) (r := r)
    (by positivity) hh hc he ?_ y.isometry hl
  intro t ht'
  simp only [ht]
  exact y.merged ha (hε t ht') (hv t ht')

end SubgroupModel
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
