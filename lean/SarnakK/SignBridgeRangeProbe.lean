module

public import SarnakK.SignBridgeShortProbe
public import SarnakK.RowSignProbeRange
public import SarnakK.RowSignKaiModel

/-!
# Combined short and long range detection from quantitative prime counts
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open PrimeClasses Malcev

theorem range_probe_of_patterns {A : BallSupply K} {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
    {Φ : Finset Letter → ℕ → Prop} {s : ℕ} (hs : 0 < s)
    (hloc : RangeLocal A e S s) (hglob : QuantitativeProbeWhere e Φ)
    (hv : CentredCounts e 2) (hpat : ShortPatterns e) : RangeProbeOn A e S Φ :=
  probe_of_short hs hloc hglob (short_probe A e hv hpat hs)

theorem range_probe_of_kai {A : BallSupply K} {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
    {Φ : Finset Letter → ℕ → Prop} {s : ℕ} (hs : 0 < s)
    (hloc : RangeLocal A e S s) (hglob : QuantitativeProbeWhere e Φ)
    (h : QuantitativeKai e) : RangeProbeOn A e S Φ :=
  range_probe_of_patterns hs hloc hglob (h.counts 2 le_rfl) h.patterns

end SarnakK.PrimeTransfer.MarkWave
