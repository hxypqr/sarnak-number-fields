module

public import SarnakK.RaisingBridgeTowerSupport

/-!
# Construction of the terminal wave tower

At positive levels each pull is paid for by the bounded number of
intersecting upper blocks. At level zero the pull is itself a unit
atom on the bottom annulus.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

theorem tower_ambient {L : ℝ} (hL : 1 < L) (J : ℕ) : 1 < 2^J*(8*L) :=
  lt_of_lt_of_le (by linarith : 1 < 8*L) (le_mul_of_one_le_left
    (by linarith : 0 ≤ 8*L) (one_le_pow₀ (by norm_num)))

set_option maxHeartbeats 1300000 in
theorem CutModel.tower_pull (model : CutModel e S) {L b : ℝ} (hL : 1 < L)
    (hb : 0 < b) {J : ℕ} (hJ : 0 < J) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ {H i h k : ℕ} {a C : ℝ} {r : InfinitePlace K → ℝ} {P : Finset (𝓞 K)},
    c ≤ C → TowerGeometry e J H L a b Y → ProfileBound r 2 → 0 < h →
    P ⊆ annulus K 2 (2^i : ℕ) → (∀ p ∈ P, WithinProfile r a (2^i : ℕ) p) →
    ∃ W : WaveTower P J H C, W.U = towerAtoms e S r J i h k L a Y := by
  obtain ⟨c,hc,hpull⟩ := model.filled_pull (tower_ambient hL J) hb
  refine ⟨c,hc,?_⟩
  filter_upwards [hpull] with Y hp
  intro H i h k a C r P hC G hr hh hsub hshape
  refine ⟨⟨towerAtoms e S r J i h k L a Y,
    towerAtoms_mono e S r J i h k hL G.margin G.positive,?_,?_⟩,rfl⟩
  · intro X hX
    exact regionWords_finite (G.terminal hr hJ hX)
  intro n hn j hj p hmem X hX
  cases j with
  | zero =>
    have h₁ : X ∈ regionCut e S (towerCuts K k n) (towerSites r J L a Y n 0)
        (towerSide i h 0) := hX
    have h₂ := region_pull_bottom (cutWords_unit model.unit) (towerBase K i h L Y)
      (p := p) (fun _ j v hv => G.bottom hr hn.le hh (hsub hmem) ⟨j,v,hv⟩) h₁
    exact WaveCost.increase (hc.trans hC) (.atom h₂)
  | succ j =>
    have hx : X ∈ regionCut e S (towerCuts K k n) (towerSites r J L a Y n (j+1))
        (towerSide i h (j+1)) := hX
    rw [towerSide_succ] at hx
    have he (x : 𝓞 K)
        (hm : onMesh e (towerSites r J L a Y n (j+1)) (2^i*towerSide i h j) (p*x)) :
        onMesh e (towerSites r J L a Y (n+1) j) (towerSide i h j) x := by
      rw [← towerSide_succ] at hm
      exact G.pull hr hn hj.le hh (hshape p hmem) hm
    rw [towerAtoms,towerCuts_succ]
    exact WaveCost.increase hC (hp (towerSide_pos _ _ hh)
      (G.filled hr n hn.le (j+1) hj.le) (G.filled hr (n+1) hn j (by omega))
      p (hsub hmem) (by positivity) he X hx)

end SarnakK.PrimeTransfer
