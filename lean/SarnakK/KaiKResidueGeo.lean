module

public import SarnakK.KaiKResidueGeoBad
public import SarnakK.KaiKResidueGeoCost

/-!
# Good and bad translated cells

Most centres stay far from every coordinate hyperplane. For each such centre,
a unit makes its normalized direction range over a fixed compact band.
The change of unit only costs a polynomial in the smoothing parameter.
-/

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

theorem cell_geometry (e : Coordinates K) : Geometry e := by
  obtain ⟨F,G,hF,hG,hfg⟩ := ball_coordinates e
  obtain ⟨L,hL,hb⟩ := balance_centres K
  have hp := zero_lt_one.trans_le hL
  refine ⟨2*L,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖G‖),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(1 + ‖F‖ * ‖G‖ * L))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*L^2*‖G‖))]
      with D hd hD hf hg N hN z hz hv
  have hd' : (1:ℝ) ≤ D := Nat.one_le_cast.mpr hd
  have hd₀ : 0 < D := hd
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr ((pow_pos hd₀ 4).trans_le hN)
  have hraw := (raw_centred e (Nat.cast_nonneg N) z).mp hz
  have hl (v : InfinitePlace K) :
      (N:ℝ)/(2*D) ≤ mixedEmbedding.normAtPlace v (arch K z) := by
    rw [show mixedEmbedding.normAtPlace v (arch K z) = v (z:K) from
      mixedEmbedding.normAtPlace_apply v (z:K)]
    exact hv v
  have hu : ‖arch K z‖ ≤ ‖G‖ * N := by
    rw [← hG]
    exact (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left hraw (norm_nonneg _))
  obtain ⟨hne,hlo,hhi⟩ := bounds_radius (by positivity) (by positivity) hl hu
  obtain ⟨u,hu'⟩ := hb z hne
  have hq := Hecke.radius_pos hne
  obtain ⟨h₁,h₂⟩ := unit_sizes hn (by positivity) hp hq hl hu hu'
  obtain ⟨hm,hml,hmr⟩ := piece_scale (pow_pos hd₀ 4) hN
  rw [Nat.cast_pow] at hml hmr
  refine ⟨u,unitChart F u,Hecke.radius (arch K z),unitChart_apply hF u,hlo,
    hhi.trans (mul_le_mul_of_nonneg_right hD hn.le),fun b hb' => ?_⟩
  exact ⟨geo_bounded hd' hp hq hm hb' hf hml hraw h₂,
    geo_inside hF hfg hd' hn hL hq hm hb' hg hmr hu' h₁⟩

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
