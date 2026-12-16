module

public import SarnakK.PrefixBridgeDensity
public import SarnakK.PrefixBridgeTolerance
public import SarnakK.PrefixBridgeBlock

/-!
# Choosing the fixed constants and the stage tolerance

The storage constants are independent of the required accuracy.
For a prescribed target and starting radius, the seed tolerance
is fixed before passing to large arithmetic slot chains.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField Hecke CellLaw PrimeTransfer Seed EntropyScale
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {P : BallSupply K}
local notation "dK" => Module.finrank ℚ K

structure PrefixTarget (L : UpperBox e Ω R U P) (C₀ r₀ c t : ℝ)
    (N₀ : ℕ) (ε κ δ : ℝ) (n : ℕ) where
  row : RowAnalysis e
  caps : PrefixCaps e c t
  balance : 1 ≤ C₀
  radius : 2*C₀*L.B*prefixOuter e*prefixFactor e ≤ r₀
  price : 1 ≤ κ
  small : 0 < δ
  sparse : PrefixSparse n δ
  total : EntropyScale.total n ≤ δ
  thin : δ ≤ 1/12
  target : 12*δ ≤ ε
  error : prefixTolerance (prefixRowPrice dK (prefixPadding e)) κ
    (prefixSliceLoss e L.B C₀ r₀) row.C δ ≤ ε
  width : 4 ≤ (Seed.radius (2^n) : ℝ)^2
  density : prefixSeedScale K (2^n) ≤ prefixDensity e C₀ (2^n)
  volume : (normCap K (2^n) : ℝ) ≤ ((Seed.radius (2^n) : ℝ)^2)^dK
  threshold : ∀ J : ℕ, (Seed.radius (2^n) : ℝ) ≤ J →
    2 ≤ (J : ℝ) ∧ t ≤ (J : ℝ) ∧
    ∀ (S : EntropySlots K) (M : ℝ) (D : PrefixSuffix S J M),
      (∀ b, κ * (1 + Real.log (S.spanSize b)) ≤ M) →
      Nonempty (PrefixTop row P S J N₀ M (κ / S.v D.last))

variable (L : UpperBox e Ω R U P)

set_option maxHeartbeats 1800000 in
theorem prefix_targets (C₀ : ℝ) (hc : 1 ≤ C₀) (r₀ : ℝ)
    (hr : 2*C₀*L.B*prefixOuter e*prefixFactor e ≤ r₀) :
    ∃ c t : ℝ, 1 ≤ c ∧ 1 ≤ t ∧ ∀ N₀ : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ κ δ : ℝ, 1 ≤ κ ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
        Nonempty (PrefixTarget L C₀ r₀ c t N₀ ε κ δ n) := by
  obtain ⟨c,t,hct⟩ := prefix_caps e
  obtain ⟨A⟩ := row_analysis e
  obtain ⟨κ,hκ,hk⟩ := A.prefix_top P
  refine ⟨c,t,hct.c_one,hct.t_one,fun N₀ ε hε => ?_⟩
  obtain ⟨H,hH,h⟩ := hk N₀
  obtain ⟨δ,hd,h₁,h₂,h₃⟩ := prefix_tolerance (prefixRowPrice dK (prefixPadding e)) κ
    (prefixSliceLoss e L.B C₀ r₀) A.C hε
  have ht : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hx := hn.comp (radius_tendsto.comp ht)
  refine ⟨κ,δ,hκ,hd,?_⟩
  filter_upwards [hn.eventually (prefix_sparse_tail hd),
    (total_limit.comp hn).eventually (eventually_le_nhds hd),
    ht.eventually (prefix_density_tail e hc),
    hx.eventually (eventually_ge_atTop (max t H))] with n hs htot hh hbig
  refine ⟨⟨A,hct,hc,hr,hκ,hd,hs,htot,h₁,h₂,h₃,hh.1,hh.2.1,hh.2.2,?_⟩⟩
  intro J hJ
  have hj : max t H ≤ (J : ℝ) := hbig.trans hJ
  have hle := (le_max_right _ _).trans hj
  exact ⟨hH.trans hle,(le_max_left _ _).trans hj,fun S M D => h S J M D hle⟩

end SarnakK.OrdinaryLaw
