module

public import SarnakK.LawEntropyRanges
public import SarnakK.LawEntropyRegular

/-!
# The explicit plan, including the small shrinkage of the row windows
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Hecke Seed CellLaw
open scoped Classical BigOperators

namespace EntropyScale

def theta (d : ℕ) (u : ℝ) := Real.exp (1 / ((1 + 4 * (d:ℝ)) * depth u))

def meshSize (d : ℕ) (C u : ℝ) := ⌈C * (1 + 4*(d:ℝ)) * slotCount u⌉₊ + 2

variable {u : ℝ} {d : ℕ}

theorem stages (hu : 1 ≤ u) : 1 ≤ (depth u : ℝ) :=
  (by linarith : 1 ≤ 100 * u).trans (Nat.le_ceil _)

theorem theta_gt (d : ℕ) (hu : 1 ≤ u) : 1 < theta d u := by
  have hp := zero_lt_one.trans_le (stages hu)
  exact Real.one_lt_exp_iff.mpr (by positivity)

theorem theta_cube (hd : 1 ≤ d) (hu : 1 ≤ u) :
    theta d u ^ (3 * depth u) ≤ 2 := by
  have hp := zero_lt_one.trans_le (stages hu)
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  rw [theta,← Real.exp_nat_mul,← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
  push_cast
  have he : 3 * (depth u : ℝ) * (1 / ((1+4*(d:ℝ)) * depth u)) = 3 / (1+4*(d:ℝ)) := by
    field_simp
  rw [he]
  refine le_trans ?_ (by linarith [Real.log_two_gt_d9] : 3/5 ≤ Real.log 2)
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)

theorem theta_le (hd : 1 ≤ d) (hu : 1 ≤ u) : theta d u ≤ 2 := by
  have h : 1 ≤ depth u := by exact_mod_cast stages hu
  exact (le_self_pow₀ (theta_gt d hu).le (by omega)).trans (theta_cube hd hu)

theorem theta_eta (d : ℕ) (hu : 1 ≤ u) : theta d u ^ (2+8*d) = Real.exp (2 / depth u) := by
  have hp := zero_lt_one.trans_le (stages hu)
  rw [theta,← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp
  ring

theorem theta_mesh (d : ℕ) (hu : 1 ≤ u) {C : ℝ} (hc : 0 ≤ C)
    {L : ℕ} (hl : meshSize d C u ≤ L) : (1 + C / L) ^ width u ≤ theta d u := by
  have hp := zero_lt_one.trans_le (stages hu)
  have hl' : 0 < L := by unfold meshSize at hl; omega
  have h₁ : C * (1 + 4*(d:ℝ)) * slotCount u ≤ L :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_add_right _ 2).trans hl))
  refine (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.add_one_le_exp (C / L)] : 1 + C / L ≤ Real.exp (C / L)) _).trans ?_
  rw [theta,← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_div_iff₀
    (by positivity) (by positivity)]
  rw [show slotCount u = depth u * width u from rfl,Nat.cast_mul] at h₁
  linarith only [h₁]

end EntropyScale

namespace EntropyGrid.Chain
open EntropyScale

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ} (B : Chain P G u)

local notation "dK" => Module.finrank ℚ K

def plan (M g : ℝ) : EntropyPlan K where
  slots := B.layer
  M₀ := M
  g₀ := g
  D := fun _ => theta dK u ^ (3*dK)
  T := B.price
  η := fun _ => theta dK u ^ (2+8*dK)

theorem regular (M g : ℝ) (hg : u ≤ g) : (B.plan M g).Regular u where
  one := B.one
  log := B.log
  seed := hg
  count := fun j _ => B.layer_size j
  quotas := fun j _ s => (B.layer_quota j s).symm.le
  growth := fun _ _ => (theta_eta dK B.one).le

def lo (j : ℕ) := scale K ((B.first / 2) * (2^j-1))

def hi (j : ℕ) := if j = 0 then 1 else scale K (B.start (j * width u) / 8)

def bill (j : ℕ) := scale K (B.start (j * width u) / 2)

end EntropyGrid.Chain
end SarnakK.OrdinaryLaw
