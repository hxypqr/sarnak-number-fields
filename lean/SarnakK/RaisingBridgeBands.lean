module

public import SarnakK.RaisingBridgeRate
public import SarnakK.RaisingBridgeAnnularLift

/-!
# Geometric data on a late prime band

The two grids, the preimage window, and the residue estimates are
uniform in the input test and the length of the lower mesh. Only
arithmetic information on the prime band is used.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


structure PrimeBand (P : Finset (𝓞 K)) (i h : ℕ) (a J Y : ℝ) : Prop where
  ne : P.Nonempty
  prime : ∀ p ∈ P, Prime (Ideal.span {p})
  inj : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P
  comparable : ∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p
  narrow : P ⊆ annulus K a (2^i : ℕ)
  size : 2/(P.card : ℝ) ≤ J*((i:ℝ)+1)/((2^i : ℕ) : ℝ)^dK
  mesh : ∀ d : ↥P, ((2^i*h : ℕ) : 𝓞 K) ∉ Ideal.span {d.val}
  volume : (∏ d : ↥P, OrdinaryLaw.mass d.val) ≤ Y^dK

structure BandGeometry (e : Coordinates K) (P : Finset (𝓞 K)) (n h : ℕ)
    (L a Y C C' E M c Z R : ℝ) : Prop where
  lo : AnnulusGrid e L Y h C 1
  hi : AnnulusGrid e (a^3*L) Y (n*h) C' (E/Y)
  sites : ∀ j v, lo.toGrid.site j v ∈ annulus K (4*L) (h*Y)
  preimage : harmonicMoment (annulus K (8*L) (h*Y/n)) (fun _ => 1) ≤ R^2
  low : (1+1) * gridScale K L Y ≤ R^2
  high : (1+E/Y) * gridScale K (a^3*L) Y ≤ R^2
  frame : ∀ [∀ d, Fintype (PrimeAlphabet P d)],
    AnnularFrame (P := P) lo hi M ((4*(n:ℝ)/h)^dK+c) (2^dK+c) Z

set_option maxHeartbeats 1400000 in
theorem band_geometry (e : Coordinates K) {L a : ℝ} (hL : 1 < L) (ha : 1 < a)
    (ha₂ : a ≤ 2) :
    ∃ C C' E M c Z R : ℝ, 0 < C' ∧ 0 < E ∧ 0 < M ∧ 0 < c ∧ 0 < Z ∧ 0 < R ∧
    ∀ᶠ i : ℕ in atTop, ∀ {h : ℕ} {P : Finset (𝓞 K)} {J Y : ℝ},
      0 < h → ((2^i : ℕ) : ℝ)^2 ≤ Y → PrimeBand P i h a J Y →
      BandGeometry e P (2^i) h L a Y C C' E M c Z R := by
  obtain ⟨C,hC,hlo⟩ := annulus_grid e hL
  obtain ⟨C',E,hC',hE,hhi⟩ := grid_at_rate e (width_step hL ha)
  obtain ⟨M,c,Z,hM,hc,hZ,n₀,hframe⟩ := annular_frames e hL ha ha₂ hC'
  obtain ⟨T,hT,hpre⟩ := annulus_harmonic_bound e (show 1 < 8*L by linarith)
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1
    ((hlo 1 zero_lt_one).and (hhi.and ((grid_sites_inside e hL).and hframe)))
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 hpre
  let R := Real.sqrt (2*C + 2*C' + T^2)
  have hR : R^2 = 2*C + 2*C' + T^2 := Real.sq_sqrt (by positivity)
  refine ⟨C,C',E,M,c,Z,R,hC',hE,hM,hc,hZ,by unfold R; positivity,?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have ht' : Tendsto (fun i : ℕ => ((2^i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop n₀),
    ht'.eventually (eventually_ge_atTop Y₀),ht'.eventually (eventually_ge_atTop X₀),
    ht'.eventually (eventually_ge_atTop E)] with i hn h₁ h₂ h₃
  intro h P J Y hh hY hband
  let n := (2:ℕ)^i
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (one_le_pow₀ (n := i) (by decide : 1 ≤ (2:ℕ)))
  have hn' := zero_lt_one.trans_le hn₁
  have h₄ : (n : ℝ) ≤ Y := (le_self_pow₀ hn₁ (by decide : 2 ≠ 0)).trans hY
  obtain ⟨hl,hu,hs,hf⟩ := hY₀ Y (h₁.trans h₄)
  have G := hl h hh
  have G' := hu (n*h) (Nat.mul_pos (by unfold n; positivity) hh)
  refine ⟨G,G',hs h hh,?_,?_,?_,?_⟩
  · have hp : (n : ℝ) ≤ h*Y/n := by
      rw [le_div_iff₀ hn',← sq]
      exact hY.trans (le_mul_of_one_le_left G.large.le (by exact_mod_cast hh))
    exact (hX₀ _ (h₂.trans hp)).trans (by rw [hR]; linarith)
  · rw [hR]
    linarith only [G.scale_upper,hC',sq_nonneg T]
  · have hv : E/Y ≤ 1 := (div_le_one G.large).mpr (h₃.trans h₄)
    rw [hR]
    exact (mul_le_mul (add_le_add_right hv (1:ℝ)) G'.scale_upper G'.scale_pos.le
      (by norm_num)).trans (by linarith only [hC,sq_nonneg T])
  intro _
  exact hf hn G G' P hband.prime hband.inj hband.narrow hband.mesh hband.volume

end SarnakK.PrimeTransfer
