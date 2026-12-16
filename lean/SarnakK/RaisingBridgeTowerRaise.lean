module

public import SarnakK.RaisingBridgeLong
public import SarnakK.RaisingBridgeTowerPull

/-!
# Lifting an interior atom at any fixed level

The directional approximation is used at the original base side with
j extra prime factors. Both norms and support follow from the tracked
profile, without any assumption about the resulting test.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Amplification

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}

set_option maxHeartbeats 1400000 in
theorem CutModel.tower_raise (model : CutModel e S) (apx : CellCutApproximation A e S)
    {L b : ℝ} (hL : 1 < L) (hb : 0 < b) (J : ℕ) :
    ∃ C₀ R : ℝ, 1 ≤ C₀ ∧ 0 < R ∧ ∀ (k n j : ℕ) {u C G ε c : ℝ},
      0 < u → C₀ ≤ C → C*u*R ≤ G → 0 < ε → 0 < c → j < J →
      ∀ᶠ i : ℕ in atTop, ∀ {h H : ℕ} {Y ξ a : ℝ} {P : Finset (𝓞 K)}
        {r : InfinitePlace K → ℝ}, n < H → ShortScale K i h Y →
        TowerGeometry e J H L a b Y → ProfileBound r 2 → A.Cell i ξ c P →
        (∀ p ∈ P, WithinProfile r a (2^i : ℕ) p) →
        ∀ X : 𝓞 K → ℂ, WaveCost (towerAtoms e S r J i h k L a Y n (j+1)) u X →
        ∃ X' : 𝓞 K → ℂ, WaveCost (towerAtoms e S r J i h k L a Y (n+1) (j+2)) (C*u) X' ∧
          Nonempty (RoundedLift P X X' ε G) := by
  obtain ⟨C₀,R,hC₀,hR,hlift⟩ := model.region_raise A (tower_ambient hL J) hb
  refine ⟨C₀,R,hC₀,hR,?_⟩
  intro k n j u C G ε c hu hC hG he hc hj
  let l := towerCuts K k n
  obtain ⟨t,ht,h₁⟩ := hlift hu (mul_le_mul_of_nonneg_right hC hu.le) hG he hc
    (show 0 ≤ (j:ℝ)+1 by positivity)
  filter_upwards [h₁ l,apx (l+2*dK) j (by omega) c t hc ht] with i hr ha
  intro h H Y ξ a P r hn hs hg hprof hp hshape X hX
  have hpush (p : 𝓞 K) (hmem : p ∈ P) (x : 𝓞 K)
      (hx : onMesh e (towerSites r J L a Y n j) (towerSide i h j) x) :
      onMesh e (towerSites r J L a Y (n+1) (j+1)) (2^i*towerSide i h j) (p*x) := by
    rw [← towerSide_succ]
    exact hg.push hprof hn hj hs.side_positive (hshape p hmem) hx
  have hfit := ha hp hs.dyadic hs.lower hs.upper
  rw [towerSide_succ] at hfit
  rw [towerAtoms,towerSide_succ,towerCuts_succ]
  exact hr (hs.tower_dyadic j) (hs.tower_lower j) (hs.tower_log j) hs.large hp
    (hg.filled hprof n hn.le j hj.le) (hg.filled hprof (n+1) hn (j+1) hj)
    hpush hfit X hX

end SarnakK.PrimeTransfer
