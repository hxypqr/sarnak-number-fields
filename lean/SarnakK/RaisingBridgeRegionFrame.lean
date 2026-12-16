module

public import SarnakK.RaisingBridgeFilled
public import SarnakK.RaisingBridgeRegionLift

/-!
# Uniform sampling data on a pair of filled regions

All constants are fixed by the ambient width and the required
relative volume. The actual prime set, side length and selected
addresses may vary with the dyadic exponent.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

structure RegionFrame (e : Coordinates K) (P J I : Finset (𝓞 K)) (n h : ℕ)
    (L Y C E ρ M c Z R : ℝ) : Prop where
  lo : RegionGrid e J L Y h C (E/Y) ρ
  hi : RegionGrid e I L Y (n*h) C (E/Y) ρ
  sites : ∀ j v, lo.full.toGrid.site j v ∈ annulus K (4*L) (h*Y)
  preimage : harmonicMoment (annulus K (8*L) (h*Y/n)) (fun _ => 1) ≤ R^2
  bound : (1+E/Y)*C ≤ R^2
  diameter : ∀ d : ↥P, ∀ v w : ↥(cube e (n*h)), d.val ∣ v.val - w.val →
    quotient d.val (v.val - w.val) ∈ centredBox e (M*h)
  counts : ∀ [∀ d, Fintype (PrimeAlphabet P d)],
    BlockCounts (cubeClasses e P (n*h)) ((4*(n:ℝ)/h)^dK+c) (2^dK+c)
  density : ∀ [∀ d, Fintype (PrimeAlphabet P d)],
    ProductDensity (fun x : GridSet K L Y => gridProb x)
      (fun d : ↥P => fun x => latticeClass d.val (-(((n*h : ℕ) : 𝓞 K)*x.val)))
      (uniformResidue (PrimeAlphabet P)) Z

set_option maxHeartbeats 1500000 in
theorem region_frames (e : Coordinates K) {L b : ℝ} (hL : 1 < L) (hb : 0 < b) :
    ∃ C E ρ M c Z R : ℝ, 0 < E ∧ 0 < ρ ∧ 0 < M ∧ 0 < c ∧ 0 < Z ∧ 0 < R ∧
    ∀ᶠ i : ℕ in atTop, ∀ {h : ℕ} {P J I : Finset (𝓞 K)} {V Y : ℝ},
      0 < h → gridRadius K i ≤ Y → PrimeBand P i h 2 V Y →
      Filled J L Y b → Filled I L Y b →
      RegionFrame e P J I (2^i) h L Y C E ρ M c Z R := by
  obtain ⟨C,E,hC,hE,hgrid⟩ := grid_at_rate e hL
  obtain ⟨M,hM,hd⟩ := row_diameter e
  obtain ⟨c,hc,hct⟩ := eventual_scaled_counts e
  obtain ⟨Z,hZ,hden⟩ := eventual_grid_density e hC
  obtain ⟨T,_,hpre⟩ := annulus_harmonic_bound e (show 1 < 8*L by linarith)
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1
    (hgrid.and ((grid_sites_inside e hL).and (hden.and (eventually_ge_atTop E))))
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 hpre
  let R := Real.sqrt (2*C+T^2)
  have hR : R^2 = 2*C+T^2 := Real.sq_sqrt (by positivity)
  have hl := zero_lt_one.trans hL
  refine ⟨C,E,b/((2*L)^dK*C),M,c,Z,R,hE,by positivity,hM,hc,hZ,by unfold R; positivity,?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have ht' : Tendsto (fun i : ℕ => ((2^i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [ht.eventually hct,ht'.eventually (eventually_ge_atTop X₀),
    (gridRadius_tendsto K).eventually (eventually_ge_atTop Y₀),gridRadius_power K 2]
    with i hi h₁ h₂ h₃
  intro h P J I V Y hh hY hp hj hI
  let n := (2:ℕ)^i
  have hn : 0 < n := by unfold n; positivity
  have hn' : 0 < (n:ℝ) := by positivity
  obtain ⟨hg,hs,hden',he⟩ := hY₀ Y (h₂.trans hY)
  have G := hg h hh
  have G' := hg (n*h) (Nat.mul_pos hn hh)
  refine ⟨G.region hl hj.sub hb hj.card,G'.region hl hI.sub hb hI.card,hs h hh,
    ?_,?_,?_,?_,?_⟩
  · have hx : (n : ℝ) ≤ h*Y/n := by
      rw [le_div_iff₀ hn',← sq]
      exact (h₃.trans hY).trans (le_mul_of_one_le_left G.large.le (by exact_mod_cast hh))
    exact (hX₀ _ (h₁.trans hx)).trans (by rw [hR]; linarith)
  · have hv := (div_le_one G.large).mpr he
    rw [hR]
    linarith only [mul_le_mul_of_nonneg_right hv hC.le,sq_nonneg T]
  · intro d
    exact hd hn (prime_sign (hp.prime d.val d.property)).1
      (fun φ => (mem_annulus.mp (hp.narrow d.property) φ).1)
  · intro _
    exact hi hh P hp.prime hp.inj hp.narrow
  intro _
  exact hden' G' P hp.prime hp.inj hp.mesh hp.volume

end SarnakK.PrimeTransfer
