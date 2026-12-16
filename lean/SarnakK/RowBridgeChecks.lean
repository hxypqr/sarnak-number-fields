module

public import SarnakK.RowBridgeConstants
public import SarnakK.RowBridgeRatio
public import SarnakK.LawEntropyObservation

/-!
# Checks on the two entropy windows before either word is chosen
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

/-- X is the coordinate diameter. The norm of a composite lies between
Y and Z. A top prime has norm in [N, 2N], contained in [Y, Z].
H bounds the number of sites in the smaller dictionaries. -/
structure RowChecks (A : RowAnalysis e) (S : EntropySlots K) (b : S.Tuple)
    (lo up : EntropyState e R U) (T : Finset (𝓞 K)) (ε : ℝ) where
  X : ℝ
  Y : ℝ
  Z : ℝ
  N : ℝ
  H : ℕ
  L : ℝ
  C : ℝ
  α : ℝ
  τ : ℝ
  εpos : 0 < ε
  small : ε ≤ 1/8
  count : 5 ≤ Fintype.card S.S
  size : Fintype.card lo.V ≤ H
  slots : ∀ l, (chosenIdeals S.ideals b l).IsPrime
  band : ∀ i, (principalRow T i).IsPrime
  injective : Function.Injective (principalRow T)
  lower : ∀ i, N ≤ (Ideal.absNorm (principalRow T i) : ℝ)
  upper : ∀ i, (Ideal.absNorm (principalRow T i) : ℝ) ≤ 2 * N
  thick : (Fintype.card ↥T : ℝ)⁻¹ ≤ ε
  cutoff : ∀ i, H^3 < Ideal.absNorm (chosenIdeals S.ideals b i)
  bound : (H : ℝ)^3 ≤ Y
  left : Y ≤ N
  right : 2*N ≤ Z
  low : ∀ d, Y ≤ (Ideal.absNorm (rowModulus (chosenIdeals S.ideals b) d) : ℝ)
  high : ∀ d, (Ideal.absNorm (rowModulus (chosenIdeals S.ideals b) d) : ℝ) ≤ Z
  start : A.threshold ≤ X
  nonneg : 0 ≤ X
  diameter : ∀ x y j, |(e (up.site x - up.site y) j : ℝ)| ≤ X
  separate : max A.d₀ A.d₁ * X ^ Module.finrank ℚ K < Y * (H : ℝ)^3
  positive : 0 < L
  ratio : (∏ s, S.rowRatio b s) ≤ ε * L
  top : (Fintype.card ↥T : ℝ)⁻¹ * Z ≤ L
  charge : lo.cap * Z / Fintype.card up.V * L * (2 * lo.budget) ≤ ε^2
  envelope_pos : 0 < C
  variance_pos : 0 < α
  tolerance : 0 < τ
  half : τ ≤ 1/2
  first : lo.cap * (2*N) * (1 + A.c * X ^ Module.finrank ℚ K / N) / Fintype.card up.V ≤ C
  second : lo.cap * (2*N * (2*N)) / Fintype.card up.V ≤ Fintype.card ↥T * α
  records : up.budget + Module.finrank ℚ K * (Real.log 4 * (Z / (H : ℝ)^12)) ≤
    Fintype.card ↥T * τ^2
  tail : α * Real.log (Fintype.card ↥T) ≤ C / 2
  variance : α ≤ ε
  price : C * τ ≤ ε

variable {A : RowAnalysis e} {S : EntropySlots K} {b : S.Tuple}
    {lo up : EntropyState e R U} {T : Finset (𝓞 K)} {ε : ℝ}
    (D : RowChecks A S b lo up T ε)

local notation "p₀" => chosenIdeals S.ideals b

theorem RowChecks.norm_pos : 0 < D.N :=
  have h : 0 < D.H := (Fintype.card_pos (α := lo.V)).trans_le D.size
  (by positivity : 0 < (D.H : ℝ)^3).trans_le (D.bound.trans D.left)

theorem RowChecks.label_lo (i) : (D.H : ℝ)^3 ≤ (Ideal.absNorm (p₀ i) : ℝ) := by
  exact_mod_cast (D.cutoff i).le

theorem RowChecks.power_nonneg : 0 ≤ D.X ^ Module.finrank ℚ K :=
  pow_nonneg D.nonneg _

include D in
theorem RowChecks.separation : RowSeparation p₀ (principalRow T) up.site := by
  refine separation_of_norms (by positivity) D.bound D.label_lo
    (fun i => D.left.trans (D.lower i)) D.low fun x y => ?_
  exact ((A.diameter D.X D.nonneg _ (D.diameter x y)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) D.power_nonneg)).trans_lt D.separate

theorem RowChecks.band_diameter : A.d₁ * D.X ^ Module.finrank ℚ K < D.N * D.N :=
  ((mul_le_mul_of_nonneg_right (le_max_right _ _) D.power_nonneg).trans_lt D.separate).trans_le
    (mul_le_mul D.left (D.bound.trans D.left) (by positivity) D.norm_pos.le)

theorem RowChecks.alphabet (hp : Pairwise (fun i j => IsCoprime (S.ideals i) (S.ideals j))) :
    (∑ i, Real.log (Ideal.absNorm (p₀ i))) ≤
      Module.finrank ℚ K * (Real.log 4 * (D.Z / (D.H : ℝ)^12)) := by
  have h : 0 < D.H := (Fintype.card_pos (α := lo.V)).trans_le D.size
  exact suffix_log_budget p₀ (chosenIdeals_coprime S.ideals hp b)
    (by exact_mod_cast show 1 ≤ D.H from h) D.label_lo D.high D.count D.slots

end SarnakK.OrdinaryLaw
