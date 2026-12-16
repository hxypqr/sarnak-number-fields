module

public import SarnakK.KaiKResiduePartitionDefs
public import SarnakK.RowSignBallBody
public import SarnakK.RowEnclosure
public import SarnakK.RaisingBridgeProfiles

/-! # Stability of the lower bounds at the infinite places on a small cube -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw Hecke MeasureTheory ColourMatrix Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
local notation "J" => Fin (Module.finrank ℚ K)

namespace CellGrid

variable {D N : ℕ}

theorem width_le (hD : 2 ≤ D) {c : ℝ} (hc : 2*c ≤ D) (N : ℕ) :
    c * ((N/D^4 : ℕ):ℝ) ≤ (N:ℝ)/(2*D) := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hd' : (0:ℝ) < D := zero_lt_one.trans_le hd
  have h : 2*c ≤ (D:ℝ)^3 := hc.trans (le_self_pow₀ hd (by decide))
  have hb : ((N/D^4 : ℕ):ℝ) * (D:ℝ)^4 ≤ N := by exact_mod_cast Nat.div_mul_le_self N (D^4)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ((N/D^4 : ℕ):ℝ) * (2*c*D) := by ring
    _ ≤ ((N/D^4 : ℕ):ℝ) * ((D:ℝ)^3*D) := by gcongr
    _ ≤ _ := by rw [← pow_succ]; exact hb

theorem propagate (e : Coordinates K) :
    ∀ᶠ D : ℕ in atTop, ∀ (N : ℕ) (t x : R), x ∈ cell e t (N/D^4) →
      Good N (D/2) x → Good N D t := by
  obtain ⟨_,G,_,hG,_⟩ := ball_coordinates e
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈2*‖G‖⌉₊]
    with D hD hc N t x hx hg w
  have hsize := width_le hD ((Nat.le_ceil _).trans (Nat.cast_le.mpr hc)) N
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hd' : (0:ℝ) < ↑(D/2 : ℕ) := by exact_mod_cast (show 0 < D/2 by omega)
  have hhalf : (N:ℝ)/(2*D) + (N:ℝ)/(2*D) ≤ w (x:K) := by
    refine le_trans ?_ (hg w)
    rw [show (N:ℝ)/(2*D) + (N:ℝ)/(2*D) = (N:ℝ)/D by field_simp; ring]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (by exact_mod_cast (show 2*(D/2) ≤ D by omega))
  have hm : ‖arch K (x-t)‖ ≤ (N:ℝ)/(2*D) := by
    rw [← hG]
    exact (G.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      (cube_raw e (cell_iff.mp hx)) (norm_nonneg _)).trans hsize)
  have h := place_norm_shift w (arch K x) (arch K t)
  rw [dist_eq_norm,← map_sub] at h
  have he (y : R) : mixedEmbedding.normAtPlace w (arch K y) = w (y:K) :=
    mixedEmbedding.normAtPlace_apply w (y:K)
  rw [he,he] at h
  linarith only [hhalf,hm,h]

end CellGrid

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
