module

public import SarnakK.TowerRanges
public import SarnakK.SignBridgePrepared

/-!
# The long side range supplies the sign argument on the whole prime ball
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}


open WeightedDescent.Harmonic

set_option maxHeartbeats 1500000 in
theorem band_of_range (hq : QuantitativeBalls K)
    (hr : ∀ A : BallSupply K, RangeRows A e S) (model : CutModel e S) :
    BandApproximation e S := by
  intro U k hk t ht
  obtain ⟨C,hC,i₀,h₀⟩ := all_rows e
  have hU := hq (fun _ => U) (.const _)
  obtain ⟨c,hc,_,V,_,hV⟩ := hU.cells (A := U) (fun _ => le_rfl)
  obtain ⟨b,hb⟩ := exists_nat_gt (max (c 0)⁻¹ t⁻¹)
  let u := b+k+1
  have hu : 0 < u := Nat.succ_pos _
  have hu' : 0 < (u:ℝ) := by positivity
  have hb' := hb.le.trans (Nat.cast_le.mpr (show b ≤ u by unfold u; omega))
  have hh := max_le_iff.mp hb'
  have hsmall : (u:ℝ)⁻¹ ≤ c 0 := (inv_le_comm₀ hu' (hc 0)).mpr hh.1
  have hε : (u:ℝ)⁻¹ ≤ t := (inv_le_comm₀ hu' ht).mpr hh.2
  obtain ⟨T,_,hT⟩ := hr U C hC (fun _ => u) (.const _) (fun _ => hu)
  filter_upwards [eventually_ge_atTop i₀,eventually_ge_atTop (V 0),eventually_ge_atTop (T 0)]
    with i hi hv h₁
  intro h hpow hlo _
  have hs : SideRange i h := ⟨hpow,Or.inr hlo⟩
  have hn : 2^i ≤ 2^i*h := Nat.le_mul_of_pos_right _ hs.pos
  have hn' : 0 < 2^i*h := lt_of_lt_of_le (by positivity) hn
  have hcell := hV 0 i hv
  have hp : U.Cell i U.r (u:ℝ)⁻¹ (U.T (2^i)) :=
    ⟨hcell.1,hcell.2.1,(div_le_div_of_nonneg_right hsmall (by positivity)).trans hcell.2.2.1,
      hcell.2.2.2⟩
  obtain ⟨hR⟩ := primeAlphabetFintype hp.prime
  let _ : ∀ d, Fintype (PrimeAlphabet (U.T (2^i)) d) := hR
  have hd := h₀ i hi hp (inv_pos.mpr hu') _ hn
  rw [inv_inv] at hd
  have ha := (hT 0 i h₁ k hk (by unfold u; omega) hp hs).cuts hn' hd
  intro f hf
  obtain ⟨g,hg,hg'⟩ := ha.fit model hn' (by positivity) hp.2.1 hp.prime f hf
  exact ⟨g,hg,hg'.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))⟩

end SarnakK.PrimeTransfer.MarkWave
