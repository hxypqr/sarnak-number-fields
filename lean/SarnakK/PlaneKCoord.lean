module

public import SarnakK.PlaneKOutcome
public import SarnakK.DetectKFlat

/-!
# Exponents for a single horizontal coordinate

Fixed independently of the comparison radius, the graph constants and the
chosen realization. This permits successive extraction of several rows.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift MarkGraph Flatten OrdinaryLaw Filter

def coordScale (s k m p : ℕ) : ℕ :=
  m+p+1 + slopePower (m+p+1) (2*(k+s+1))*100

def coordLoss (s k m p : ℕ) : ℕ :=
  let t := m+p+1
  let d := 2*(k+s+1)
  m + derivativePower t d + slopePower t d + 3

def coordHeight (s k m p : ℕ) : ℕ :=
  let t := m+p+1
  let d := 2*(k+s+1)
  coordLoss s k m p + (m + rowPower t d (k+s+1)) + (m+k+2*s+2)

theorem coordScale_pos (s k m p : ℕ) : 0 < coordScale s k m p := by unfold coordScale; omega

theorem coordLoss_pos (s k m p : ℕ) : 0 < coordLoss s k m p := by dsimp only [coordLoss]; omega

theorem coordHeight_pos (s k m p : ℕ) : 0 < coordHeight s k m p := by dsimp only [coordHeight]; omega

theorem coord_error {D U : ℝ} {q m d j : ℕ} (hD : 2 ≤ D)
    (hd : (d:ℝ) ≤ D) (hu : 0 ≤ U) (hu' : U ≤ D)
    (hq : (q:ℝ) ≤ D^m) {l : ℕ} (hl : m+j+3 ≤ l) :
    (q:ℝ)*d*D^j*U+1 ≤ D^l := by
  have h₁ : 1 ≤ D := by linarith
  have hb : 0 < D := by linarith
  have h₂ : (q:ℝ)*d*D^j*U ≤ D^(m+j+2) := by
    calc
      _ ≤ D^m*D*D^j*D := by gcongr
      _ = _ := by rw [pow_add D (m+j),pow_add D m]; ring
  calc
    _ ≤ D^(m+j+2)+D^(m+j+2) := add_le_add h₂ (one_le_pow₀ h₁)
    _ ≤ D^(m+j+3) := by rw [pow_succ' D (m+j+2),← two_mul]; gcongr
    _ ≤ _ := pow_le_pow_right₀ h₁ hl

theorem coord_volume {D Y N α : ℝ} {k l : ℕ} (hD : 1 ≤ D) (ha : 0 < α)
    (hα : α⁻¹ ≤ D) (hy : 0 ≤ Y) (hl : k+1 ≤ l) :
    (D^l)⁻¹*Y*N^2 ≤ (D^k)⁻¹*(α*Y)*N^2 := by
  have hd := zero_lt_one.trans_le hD
  have h : (D^l)⁻¹ ≤ (D^k)⁻¹*α := by
    refine (inv_anti₀ (by positivity) (pow_le_pow_right₀ hD hl)).trans ?_
    rw [pow_succ,mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity) hα).trans_eq (inv_inv α))
      (by positivity)
  rw [← mul_assoc (D^k)⁻¹]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hy) (sq_nonneg _)

end SarnakK.PrimeTransfer.ArchPeriod
