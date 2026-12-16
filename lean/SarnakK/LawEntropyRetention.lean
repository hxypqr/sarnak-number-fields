module

public import SarnakK.LawEntropyLayer

/-!
# The retention probability and the two parts of the dictionary budget

At step j we keep a fraction exp(-g/2) of the messages and increase
g by a factor of 13/10. A single bound on the product of the exclusion
penalties pays both for the information error and for the retained
messages. The second half of the new budget is reserved for residues.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open scoped BigOperators

def retain (g : ℝ) := Real.exp (-g / 2)

def nextRate (g : ℝ) := 13 * g / 10

def infoCharge (g : ℝ) (k : ℕ) :=
  2 * Real.sqrt ((2:ℝ)^k)⁻¹ + Real.exp (-g / 10)

theorem infoCharge_nonneg (g : ℝ) (k : ℕ) : 0 ≤ infoCharge g k := by
  unfold infoCharge
  positivity

variable {H V X D M c g R N : ℝ}

/-- The factor 2^k from using the upper ends of all norm intervals
is cancelled by the diagonal mass 2^(-k). -/
theorem retention_error (k : ℕ) (hH : 0 < H) (hX : 0 ≤ X) (hR : 0 ≤ R)
    (hold : M * c ≤ V * Real.exp (-g)) (hsize : V * X ≤ D * H)
    (hprice : 8 * D * R ≤ Real.exp (g / 10)) :
    2 * Real.sqrt ((2:ℝ)^k)⁻¹ +
      Real.sqrt (Real.sqrt
        (8 * (((M / H) * (2^k * X) * R) * ((2:ℝ)^k)⁻¹ * c / retain g))) ≤
        infoCharge g k := by
  have ht : 0 < retain g := Real.exp_pos _
  unfold infoCharge
  refine add_le_add le_rfl (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,
    Real.sqrt_le_iff.mpr ⟨sq_nonneg _,?_⟩⟩)
  calc
    _ = 8 * (M * c * X) * R / (H * retain g) := by field_simp
    _ ≤ 8 * (D * H * Real.exp (-g)) * R / (H * retain g) := by
      have h : M * c * X ≤ D * H * Real.exp (-g) := calc
        _ ≤ V * Real.exp (-g) * X := mul_le_mul_of_nonneg_right hold hX
        _ = V * X * Real.exp (-g) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le
      gcongr
    _ = 8 * D * R * (Real.exp (-g) / retain g) := by field_simp
    _ ≤ Real.exp (g / 10) * (Real.exp (-g) / retain g) :=
      mul_le_mul_of_nonneg_right hprice (by positivity)
    _ = _ := by
      rw [retain,← Real.exp_sub,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_nat_mul]
      congr 1
      push_cast
      ring

theorem retention_price (hD : 1 ≤ D) (hprice : 8 * D * R ≤ Real.exp (g / 10))
    (hR : 0 ≤ R) : D * R^2 * (retain g * Real.exp (-g)) ≤
      Real.exp (-nextRate g) / 2 := by
  have hd : 0 ≤ D := zero_le_one.trans hD
  have h : 2 * D * R^2 ≤ (Real.exp (g / 10))^2 := calc
    _ ≤ (8 * D * R)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hD (show 0 ≤ D * R^2 by positivity)]
    _ ≤ _ := by gcongr
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  calc
    _ = 2 * D * R^2 * (retain g * Real.exp (-g)) := by ring
    _ ≤ (Real.exp (g / 10))^2 * (retain g * Real.exp (-g)) :=
      mul_le_mul_of_nonneg_right h (by unfold retain; positivity)
    _ = _ := by
      rw [retain,nextRate,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
      congr 1
      push_cast
      ring

theorem retention_cost (hH : 0 ≤ H) (hV : 0 ≤ V) (hN : 0 ≤ N) (hNX : N ≤ X)
    (hR : 0 ≤ R) (hD : 1 ≤ D) (hold : M * c ≤ V * Real.exp (-g))
    (hsize : V * X ≤ D * H) (hprice : 8 * D * R ≤ Real.exp (g / 10))
    {P : ℝ} (hpublic : M * R^2 * P ≤ H * Real.exp (-nextRate g) / 2) :
    M * R^2 * (P + retain g * (N * c)) ≤ H * Real.exp (-nextRate g) := by
  have ht : 0 < retain g := Real.exp_pos _
  have h : M * c * N ≤ D * H * Real.exp (-g) := calc
    _ ≤ V * Real.exp (-g) * N := mul_le_mul_of_nonneg_right hold hN
    _ = V * N * Real.exp (-g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hNX hV).trans hsize) (Real.exp_pos _).le
  have hr : M * R^2 * (retain g * (N * c)) ≤ H * Real.exp (-nextRate g) / 2 := calc
    _ = M * c * N * (R^2 * retain g) := by ring
    _ ≤ D * H * Real.exp (-g) * (R^2 * retain g) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = H * (D * R^2 * (retain g * Real.exp (-g))) := by ring
    _ ≤ H * (Real.exp (-nextRate g) / 2) :=
      mul_le_mul_of_nonneg_left (retention_price hD hprice hR) hH
    _ = _ := by ring
  rw [mul_add]
  linarith only [hr,hpublic]

end SarnakK.OrdinaryLaw
