module

public import SarnakK.RowBridgeDistances
public import SarnakK.RowBridgeMass

/-!
# Joint mass and site distortion after shrinking a balanced window
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)

theorem window_loss {d : ℕ} {θ M V H J p z : ℝ} (hθ : 1 ≤ θ)
    (hm : 0 < M) (hv : 0 < V) (hh : 0 < H) (hj : 0 < J)
    (hz : 0 ≤ z) (hp : 0 ≤ p) (hd : p ≤ θ*z)
    (hs : M*z ≤ θ^d*V) (ht : H*z ≤ θ^(3*d)*J) :
    V⁻¹ * (p^2 * H / J) ≤ θ^(2+8*d) * M⁻¹ := by
  rw [← div_eq_inv_mul,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hm,
    div_mul_eq_mul_div,div_le_iff₀ hj]
  calc
    _ ≤ (θ*z)^2 * H * M := by gcongr
    _ = θ^2 * (M*z) * (H*z) := by ring
    _ ≤ θ^2 * (θ^d*V) * (θ^(3*d)*J) := by gcongr
    _ = θ^(2+d+3*d) * V * J := by rw [pow_add,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hθ (by omega : 2+d+3*d ≤ 2+8*d)) hv.le) hj.le

variable {G : RowGeometry e} {A B : EntropyWindow e R U}
    (s : BalancedWindow G A) (t : BalancedWindow G B) {θ z : ℝ}

theorem BalancedWindow.site_counts (hθ : 1 ≤ θ) (he : t.scale = s.scale*z)
    (hl : (s.L : ℝ)/θ^3 ≤ t.L) :
    Fintype.card A.V * z ≤ θ^(3*dK) * Fintype.card B.V := by
  have h₁ : (2 : ℝ)*s.L+1 ≤ θ^3*(2*t.L+1) := by
    linarith only [(div_le_iff₀ (by positivity : 0 < θ^3)).mp hl,
      one_le_pow₀ (n := 3) hθ]
  rw [s.count,t.count,he,pow_mul]
  have ht : 0 < s.scale * z := t.scale_pos.trans_eq he
  calc
    _ = s.scale * z * (2*(s.L:ℝ)+1)^dK := by ring
    _ ≤ s.scale * z * (θ^3 * (2*(t.L:ℝ)+1))^dK :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _) ht.le
    _ = _ := by rw [mul_pow]; ring

theorem BalancedWindow.time_mass (hR : Tendsto R (U : Filter ℕ) atTop)
    (hθ : 1 ≤ θ) (he : t.scale = s.scale*z) (hr : t.r = s.r/θ) :
    A.law.real Set.univ * z = θ^dK * B.law.real Set.univ := by
  rw [s.shape.mass hR,t.shape.mass hR,hr]
  change s.scale * _ * z = θ^dK * (t.scale * _)
  rw [he,← mul_assoc,mul_comm (θ^dK),mul_assoc (s.scale*z),← mul_pow,
    show θ*(2*(s.r/θ)) = 2*s.r by field_simp]
  ring

theorem BalancedWindow.loss (hR : Tendsto R (U : Filter ℕ) atTop)
    (hθ : 1 ≤ θ) (he : t.scale = s.scale*z) (hr : t.r = s.r/θ)
    (hl : (s.L : ℝ)/θ^3 ≤ t.L) {m : Ideal (𝓞 K)}
    (hd : (Ideal.absNorm m : ℝ) ≤ θ*z) :
    (B.law.real Set.univ)⁻¹ * ((Ideal.absNorm m : ℝ)^2 * Fintype.card A.V / Fintype.card B.V) ≤
      θ^(2+8*dK) * (A.law.real Set.univ)⁻¹ := by
  have hz := pos_of_mul_pos_right (t.scale_pos.trans_eq he) s.scale_pos.le
  exact window_loss hθ A.positive B.positive (by positivity) (by positivity)
    hz.le (by positivity) hd (s.time_mass t hR hθ he hr).le (s.site_counts t hθ he hl)

end SarnakK.OrdinaryLaw
