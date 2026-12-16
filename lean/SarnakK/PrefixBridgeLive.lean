module

public import SarnakK.PrefixBridgeJoint
public import SarnakK.RowBridgeSeedLayouts

/-!
# Building the stage directly from an initial dictionary

Running the row geometry supplies the two indexed histories and
their retained windows. The slow scale is large enough for every
suffix simultaneously, so no new choice of the initial state is
needed for the selected top radius.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke CellLaw PrimeTransfer Seed EntropyScale EntropyGrid
open scoped Classical BigOperators

theorem prefix_slow_tail {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (slow n)⁻¹ ≤ δ := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^18) atTop atTop :=
    (tendsto_pow_atTop (by decide : (18:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact (Real.tendsto_exp_atTop.comp ht).inv_tendsto_atTop.eventually (eventually_le_nhds hδ)

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {P : BallSupply K}
    {L : UpperBox e Ω R U P}
    {C L₁ : ℕ} {A : Source P} {G : Mesh K C L₁} {n : ℕ}
    {r₀ c t : ℝ} {N₀ : ℕ} {ε κ δ : ℝ}
    (G₀ : RowGeometry e)
    (Z : PrefixTarget L G₀.B r₀ c t N₀ ε κ δ n) (s : Start e R U n r₀ δ) (B : Chain A G n)
local notation "dK" => Module.finrank ℚ K
local notation "ξ" => prefixSliceLoss e L.B G₀.B r₀
local notation "j₀" => early (n : ℝ)
local notation "j₁" => depth (n : ℝ)

include Z in
set_option maxHeartbeats 5000000 in
theorem PrefixTarget.from_rows (hR : Tendsto R (U : Filter ℕ) atTop)
    (hP : ∀ N, ∀ p ∈ P.T N, ∀ x : Fin dK → ℝ, ‖timeMul e p x‖ ≤ 3 * (N : ℝ) * ‖x‖)
    (hB : B.first = initial n) (hg : (n : ℝ) ≤ s.g)
    (hq : 1 + Real.log (2 * (Ideal.absNorm (s.P.D.period s.η) : ℝ)) ≤
      (normCap K s.P.D.m:ℝ)^3)
    (hfit : B.Fits s.cut.ceiling s.g G₀.C s.side)
    (hM : (slow n)⁻¹ ≤ δ)
    (hMod : ξ * (slow n)^6 ≤ Real.exp ((B.plan s.cut.ceiling s.g).g j₀))
    (hLast : ξ * (slow n)^3 * (B.height j₀ : ℝ)^6 ≤ Real.exp ((B.plan s.cut.ceiling s.g).g j₁))
    (hLarge : (slow n)^2 ≤ B.height j₀)
    (hCost : ∀ a l, a+l ≤ slotCount n → ∀ b, (B.block a l).penalty b ≤ slow n)
    (hLog : ∀ a l, a+l ≤ slotCount n → ∀ b,
      κ * (1 + Real.log ((B.block a l).spanSize b)) ≤ slow n) :
    ∃ (N : ℕ) (H W : ℝ) (D : PrefixStage L N), N₀ ≤ N ∧ 1 ≤ H ∧ 1 ≤ W ∧
      Real.log N / H ≤ ε ∧ (H^5 * W) * Real.log N / (N : ℝ)^dK ≤ ε ∧
      D.Control c t H W ε := by
  obtain ⟨F,X,Y,hX,hx,hy,hl,hu⟩ := s.row_layouts B G₀ hR hB hq hfit
  have hL := prefix_mesh (show 1 ≤ dK from Module.finrank_pos) G₀.large hfit.mesh
  refine Z.joint s B hR hP hB hg hL F X Y hX hx hy hl hu hM hMod hLast hLarge ?_ ?_
  · rw [hy]
    exact hCost _ _ (prefix_slots B.one).le
  · rw [hy]
    exact hLog _ _ (prefix_slots B.one).le

end SarnakK.OrdinaryLaw
