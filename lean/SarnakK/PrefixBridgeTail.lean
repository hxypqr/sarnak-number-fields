module

public import SarnakK.PrefixBridgeLive
public import SarnakK.LawEntropySlow

/-!
# The stage theorem on the large seed tail

The remaining data are the initial entropy dictionary and an
arithmetic grid satisfying the iteration parameters. The actual
joint observation, its common prime radius, storage budget and
mean-square control are all produced here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter NumberField Hecke PrimeTransfer Seed EntropyScale EntropyGrid
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {P : BallSupply K}
    (L : UpperBox e Ω R U P)
    {r₀ c t : ℝ} {N₀ : ℕ} {ε κ δ : ℝ}
local notation "dK" => Module.finrank ℚ K

set_option maxHeartbeats 3800000 in
theorem prefix_stage_tail (A : Source P) (C : ℕ) (G₀ : RowGeometry e)
    (hκ : 1 ≤ κ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Mesh K C (meshSize dK G₀.C n)},
      ∀ B : Chain A G n, ∀ s : Start e R U n r₀ δ,
      PrefixTarget L G₀.B r₀ c t N₀ ε κ δ n →
      Tendsto R (U : Filter ℕ) atTop →
      (∀ N, ∀ p ∈ P.T N, ∀ x : Fin dK → ℝ, ‖timeMul e p x‖ ≤ 3 * (N : ℝ) * ‖x‖) →
      B.first = initial n → (n : ℝ) ≤ s.g →
      1 + Real.log (2 * (Ideal.absNorm (s.P.D.period s.η) : ℝ)) ≤
        (normCap K s.P.D.m:ℝ)^3 →
      B.Fits s.cut.ceiling s.g G₀.C s.side →
      ∃ (N : ℕ) (H W : ℝ) (D : PrefixStage L N), N₀ ≤ N ∧ 1 ≤ H ∧ 1 ≤ W ∧
        Real.log N / H ≤ ε ∧ (H^5 * W) * Real.log N / (N : ℝ)^dK ≤ ε ∧
        D.Control c t H W ε := by
  have hc : 0 ≤ G₀.C := le_trans (by norm_num) G₀.large
  filter_upwards [prefix_slow_tail hδ,
    slow_tail A C hc (prefixSliceLoss e L.B G₀.B r₀) κ hκ] with n hM hSlow
  intro G B s Z hR hP hB hg hq hfit
  have h := hSlow B hB s.cut.ceiling s.g hg
  exact PrefixTarget.from_rows G₀ Z s B hR hP hB hg hq hfit hM h.first h.last h.height
    h.penalty h.density

end SarnakK.OrdinaryLaw
