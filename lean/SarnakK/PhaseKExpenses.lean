module

public import SarnakK.PhaseKPower

/-!
# Combining packing, retained density and derivative losses
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped Classical BigOperators


variable {D X H v α Y L U B C S R : ℝ} {t k i j u d : ℕ}

def slopePower (t d : ℕ) := densityPower t (d+1)+1
def derivativePower (t d : ℕ) := costPower t (slopePower t d * 16) t d
def totalPower (t d : ℕ) := slopePower t d + derivativePower t d + t + 2
def rowPower (t d u : ℕ) := derivativePower t d + u + 2

theorem packing_price (hD : 1 ≤ D) (hx : 0 < X) (hh : 0 < H)
    (hv : 0 < v) (hα : 0 < α) (h : v^d/α ≤ D) (he : i+1 ≤ j)
    (hr : (D^i)⁻¹ ≤ R) :
    X^d/D^j ≤ R*(α*(X/(v*H))^d)*H^d := by
  have hd : 0 < D := by linarith
  calc
    _ ≤ X^d/D^(i+1) := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hD he)
    _ ≤ X^d/(D^i*(v^d/α)) := by
      rw [pow_succ]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left h (by positivity))
    _ = (D^i)⁻¹*(α*(X/(v*H))^d)*H^d := by rw [div_pow,mul_pow]; field_simp
    _ ≤ _ := by gcongr

theorem row_price (hx : 2 ≤ X) (hd : 0 ≤ D) (hD : D ≤ X)
    (hy : 0 ≤ Y) (hY : Y ≤ X) (hb : Power D (derivativePower t d) B)
    (hu : 0 ≤ U) (hU : U ≤ X^u) :
    Y*(B+U) ≤ X^rowPower t d u := by
  have h : Power X (derivativePower t d) B := ⟨hb.1,hb.2.trans (pow_le_pow_left₀ hd hD _)⟩
  have h' := Power.add h (show Power X u U from ⟨hu,hU⟩) hx
  rw [rowPower,show derivativePower t d + u + 2 = 1+(derivativePower t d + u + 1) by omega]
  exact ((show Power X 1 Y from ⟨hy,by simpa⟩).mul h').2

theorem cost_price (hD : 1 ≤ D) (h : B ≤ D^(derivativePower t d)) (hb : 0 ≤ B)
    (hl : C*(2*L) ≤ D) :
    C*B*(2*L) ≤ D^totalPower t d := by
  rw [mul_right_comm]
  have hd : 0 ≤ D := by linarith
  refine (mul_le_mul hl h hb hd).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hD (by unfold totalPower; omega)

theorem retained (ι κ : Type) [Fintype ι] [Fintype κ]
    (hD : 1 ≤ D) (hC : 0 < C) (hB : 0 < B)
    (h₁ : 8*C*(cap ι κ d*B)^2 ≤ D) (h₂ : 4*cap ι κ d*B ≤ D) (t : ℕ) :
    let ρ := finalDensity ι κ d C B (D^t)⁻¹
    (D^densityPower t (d+1))⁻¹ ≤ ρ ∧
    (D^slopePower t d)⁻¹ ≤ ρ/(4*cap ι κ d*B) := by
  have hc : 0 < cap ι κ d := by unfold cap; positivity
  have hd : 0 < D := by linarith
  have hh := density_power hD hC hB hc h₁ (le_refl ((D^t)⁻¹)) (d+1)
  refine ⟨hh,?_⟩
  rw [slopePower,pow_succ,mul_inv,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h₂).trans
    (div_le_div_of_nonneg_right hh (by positivity))

end SarnakK.Flatten
