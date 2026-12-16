module

public import SarnakK.RowBridgeChecks
public import SarnakK.RowBridgeTerms
public import SarnakK.RowBridgeAlphabet

/-!
# Constructing all row tolerances from the slow growth budget
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}

/-- The constants are independent of the selected words. The entropy
budgets enter only through the two size inequalities of RowRegime. -/
structure RowGrowth (A : RowAnalysis e) (S : EntropySlots K) (b : S.Tuple)
    (lo up : EntropyState e R U) (T : Finset (𝓞 K)) (M : ℝ) where
  X : ℝ
  Y : ℝ
  Z : ℝ
  N : ℝ
  H : ℕ
  regime : RowRegime M H (Fintype.card lo.V) (Fintype.card up.V) Y Z (Fintype.card ↥T)
    lo.cap lo.budget up.budget
  count : 5 ≤ Fintype.card S.S
  slots : ∀ l, (chosenIdeals S.ideals b l).IsPrime
  band : ∀ i, (principalRow T i).IsPrime
  injective : Function.Injective (principalRow T)
  lower : ∀ i, N ≤ (Ideal.absNorm (principalRow T i) : ℝ)
  upper : ∀ i, (Ideal.absNorm (principalRow T i) : ℝ) ≤ 2 * N
  cutoff : ∀ i, H^3 < Ideal.absNorm (chosenIdeals S.ideals b i)
  left : Y ≤ N
  right : 2*N ≤ Z
  low : ∀ d, Y ≤ (Ideal.absNorm (rowModulus (chosenIdeals S.ideals b) d) : ℝ)
  high : ∀ d, (Ideal.absNorm (rowModulus (chosenIdeals S.ideals b) d) : ℝ) ≤ Z
  start : A.threshold ≤ X
  nonneg : 0 ≤ X
  diameter : ∀ x y j, |(e (up.site x - up.site y) j : ℝ)| ≤ X
  volume : X ^ Module.finrank ℚ K ≤ M * Fintype.card up.V
  ratio : (∏ s, S.rowRatio b s) ≤ M
  constants : max A.d₀ A.d₁ ≤ M
  packing : A.c ≤ M
  degree : Module.finrank ℚ K * Real.log 4 ≤ M

variable {A : RowAnalysis e} {S : EntropySlots K} {b : S.Tuple}
    {lo up : EntropyState e R U} {T : Finset (𝓞 K)} {M : ℝ}
    (s : RowGrowth A S b lo up T M)

theorem RowGrowth.height : 2 ≤ s.H := by
  have h := s.regime.slow.trans s.regime.maximal
  exact_mod_cast (by norm_num : (2:ℝ) ≤ 8).trans h

set_option maxHeartbeats 2000000 in
/-- Pick a single clipping level, a single tail cutoff and a single
entropy allowance, uniformly over all prefixes and suffixes. -/
def RowGrowth.checks : RowChecks A S b lo up T M⁻¹ where
  X := s.X
  Y := s.Y
  Z := s.Z
  N := s.N
  H := s.H
  L := M^2
  C := s.H
  α := M⁻¹
  τ := (M * s.H)⁻¹
  εpos := inv_pos.mpr s.regime.M_pos
  small := by rw [one_div]; exact inv_anti₀ (by norm_num) s.regime.slow
  count := s.count
  size := Nat.cast_le.mp s.regime.size
  slots := s.slots
  band := s.band
  injective := s.injective
  lower := s.lower
  upper := s.upper
  thick := inv_anti₀ s.regime.M_pos s.regime.band
  cutoff := s.cutoff
  bound := s.regime.separation
  left := s.left
  right := s.right
  low := s.low
  high := s.high
  start := s.start
  nonneg := s.nonneg
  diameter := s.diameter
  separate := s.regime.gap (pow_nonneg s.nonneg _) s.volume s.constants
  positive := pow_pos s.regime.M_pos _
  ratio := s.ratio.trans_eq (by rw [sq,inv_mul_cancel_left₀ s.regime.M_pos.ne'])
  top := s.regime.top
  charge := s.regime.charge
  envelope_pos := s.regime.H_pos
  variance_pos := inv_pos.mpr s.regime.M_pos
  tolerance := inv_pos.mpr (mul_pos s.regime.M_pos s.regime.H_pos)
  half := s.regime.temperature
  first := s.regime.envelope (pow_nonneg s.nonneg _) s.volume s.packing
    ((pow_pos s.regime.H_pos _).trans_le (s.regime.separation.trans s.left)) s.right
  second := s.regime.variance
    ((pow_pos s.regime.H_pos _).trans_le (s.regime.separation.trans s.left)) s.right
  records := s.regime.record s.degree
  tail := s.regime.exponential_tail
  variance := le_rfl
  price := s.regime.price

end SarnakK.OrdinaryLaw
