module

public import SarnakK.KaiKResidueGeoChart
public import SarnakK.KaiKResidueGeoWalls

/-! # Bounds for the wall parameters and support after balancing -/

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
local notation "V" => mixedEmbedding.mixedSpace K
local notation "J" => Fin (Module.finrank ℚ K)

variable {M L C h l N D Q b : ℝ}

theorem geo_cost (hd : 1 ≤ D) (hm : 0 ≤ M) (hfit : 2*M ≤ D)
    (hl : 0 ≤ l) (hsize : N/(2*D^4) ≤ l) :
    M*N ≤ (D+1)^8 * l := by
  have hp := zero_lt_one.trans_le hd
  have hh := (div_le_iff₀ (by positivity)).mp hsize
  calc
    _ ≤ M * (l * (2*D^4)) := mul_le_mul_of_nonneg_left hh hm
    _ = 2*M * D^4 * l := by ring
    _ ≤ D * D^4 * l := by gcongr
    _ = D^5 * l := by ring
    _ ≤ (D+1)^8 * l := by
      refine mul_le_mul_of_nonneg_right ?_ hl
      exact (pow_le_pow_right₀ hd (show 5 ≤ 8 by decide)).trans
        (pow_le_pow_left₀ hp.le (by linarith) _)

theorem geo_near (hd : 1 ≤ D) (hn : 0 < N) (hL : 0 < L) (hq : 0 < Q)
    (hfit : 8*L^2*C ≤ D) (hl : 0 ≤ l) (hsize : l*D^4 ≤ N) :
    L*Q*(2*D)/N * (C*(2*(l/Q))) ≤ (2*L)⁻¹ := by
  have hp := zero_lt_one.trans_le hd
  rw [← one_div,le_div_iff₀ (by positivity)]
  calc
    _ = (8*L^2*C * (l*D))/N := by field_simp; ring
    _ ≤ 1 := by
      rw [div_le_one hn]
      refine (mul_le_mul_of_nonneg_right hfit (by positivity : 0 ≤ l*D)).trans ?_
      rw [mul_left_comm,← sq]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hd (show 2 ≤ 4 by decide)) hl).trans hsize

variable {F : mixedEmbedding.mixedSpace K →L[ℝ] (Fin (Module.finrank ℚ K) → ℝ)}
    {G : (Fin (Module.finrank ℚ K) → ℝ) →L[ℝ] mixedEmbedding.mixedSpace K}
    {e : Coordinates K} {u : (𝓞 K)ˣ} {z : 𝓞 K} {m : ℕ}

theorem geo_bounded (hd : 1 ≤ D) (hL : 0 < L) (hq : 0 < Q) (hm : 0 < m)
    (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hfit : 2*(1 + ‖F‖ * ‖G‖ * L) ≤ D) (hsize : N/(2*D^4) ≤ m)
    (hz : ‖rawTime e z‖ ≤ N) (hu : ‖arch K (↑u⁻¹)‖ ≤ ‖G‖*N*L/Q) :
    (cellWalls e (unitChart F u) Q z m D b).Bounded ((D+1)^8) := by
  have hc := geo_cost hd (by positivity : 0 ≤ 1 + ‖F‖ * ‖G‖ * L) hfit
    (Nat.cast_nonneg _) hsize
  have hn := (norm_nonneg _).trans hz
  have h₁ : D ≤ (D+1)^8 := by
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (by linarith) (by decide : 8 ≠ 0))
  refine walls_control (by positivity) hd hb h₁ ?_ ?_
  · refine (unitChart_norm F u).trans
      ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans ?_)
    rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hq.le
    linarith only [hc,hn]
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hq.le
    linarith only [hc,hz,show 0 ≤ ‖F‖ * ‖G‖ * L * N by positivity]

theorem geo_inside (hF : ∀ x, F (arch K x) = rawTime e x) (hg : ∀ t, F (G t) = t)
    (hd : 1 ≤ D) (hn : 0 < N) (hL : 1 ≤ L) (hq : 0 < Q) (hm : 0 < m)
    (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hfit : 8*L^2*‖G‖ ≤ D) (hsize : (m:ℝ)*D^4 ≤ N)
    (hc : Q⁻¹ • arch K (z*u.val) ∈ mixedBand K L) (hu : ‖arch K u.val‖ ≤ L*Q*(2*D)/N) :
    (cellWalls e (unitChart F u) Q z m D b).Inside (mixedBand K (2*L)) := by
  intro x hx
  let c := Q⁻¹ • arch K (z*u.val)
  have hh : (walls (unitChart F u) (unitChart F u c) (m/Q) D b).weight x ≠ 0 := by
    rw [show unitChart F u c = Q⁻¹ • rawTime e z by
      unfold c; rw [map_smul,unitChart_apply hF]]
    exact hx
  have hv := walls_close (by positivity) hd hb hh
  refine band_close hL hc ((unitChart_inverse hg u (x-c)).trans ?_)
  refine le_trans ?_ (geo_near hd hn (zero_lt_one.trans_le hL) hq hfit
    (Nat.cast_nonneg m) hsize)
  exact mul_le_mul hu (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    (by positivity) ((norm_nonneg _).trans hu)

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
