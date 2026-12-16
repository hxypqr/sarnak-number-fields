module

public import SarnakK.RaisingBridgeTowerBase

/-!
# All geometric conditions for the final levels

A fixed number of increments permits a single choice of the cell
diameter. The same radius threshold and relative volume bound then
work for every profile of such a cell.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


structure TowerGeometry (e : Coordinates K) (J H : ℕ) (L a b Y : ℝ) : Prop where
  wide : 1 < L
  margin : 1 < a
  positive : 0 < Y
  room : ∀ n ≤ H, a*towerWidth L a n ≤ 8*L
  edges : ∀ n ≤ H, ShapeEdges e a (2^J) (towerWidth L a n) Y
  filled : ∀ {r : InfinitePlace K → ℝ}, ProfileBound r 2 → ∀ n ≤ H, ∀ j ≤ J,
    Filled (towerSites r J L a Y n j) (2^J*(8*L)) Y b

theorem tower_geometry (e : Coordinates K) (J H : ℕ) {L : ℝ} (hL : 1 < L) :
    ∃ a b : ℝ, 1 < a ∧ 0 < b ∧ ∀ᶠ Y : ℝ in atTop, TowerGeometry e J H L a b Y := by
  obtain ⟨a,ha,hwidth⟩ := tower_margin hL H
  have hR : (1:ℝ) ≤ 2^J := one_le_pow₀ (by norm_num)
  obtain ⟨b,hb,hfill⟩ := filled_shapes e hR (show 1 < 8*L by linarith)
  have he : ∀ᶠ Y : ℝ in atTop, ∀ n ∈ Finset.range (H+1),
      ShapeEdges e a (2^J) (towerWidth L a n) Y :=
    (eventually_all_finset _).mpr fun n _ =>
      shape_edges e ha (by positivity) (one_lt_two.trans_le (towerWidth_large hL ha n))
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [he,hfill,eventually_gt_atTop (0:ℝ)] with Y h₁ h₂ hy
  refine ⟨hL,ha,hy,hwidth,fun n hn => h₁ n (Finset.mem_range.mpr (by omega)),?_⟩
  intro r hr n hn j hj
  have hw := towerWidth_large hL ha n
  exact h₂ (hr.power hj) hw ((le_mul_of_one_le_left (by linarith : 0 ≤ towerWidth L a n)
    ha.le).trans (hwidth n hn))

variable {e : Coordinates K} {r : InfinitePlace K → ℝ} {J H i n j h : ℕ}
    {L a b Y : ℝ} (G : TowerGeometry e J H L a b Y)

theorem towerSide_pos (i j : ℕ) (hh : 0 < h) : 0 < towerSide i h j := by
  unfold towerSide
  positivity

include G in
theorem TowerGeometry.push (hr : ProfileBound r 2) (hn : n < H) (hj : j < J)
    (hh : 0 < h) {p x : 𝓞 K} (hp : WithinProfile r a (2^i : ℕ) p)
    (hx : onMesh e (towerSites r J L a Y n j) (towerSide i h j) x) :
    onMesh e (towerSites r J L a Y (n+1) (j+1)) (towerSide i h (j+1)) (p*x) := by
  have hp' := hr.power (show j+1 ≤ J from hj)
  unfold towerSites
  rw [pow_succ' r] at hp' ⊢
  rw [towerWidth_succ,towerSide_succ]
  exact (G.edges n hn.le).push (by positivity) (towerSide_pos _ _ hh)
    (hr.power hj.le) hp' hp hx

include G in
theorem TowerGeometry.pull (hr : ProfileBound r 2) (hn : n < H) (hj : j < J)
    (hh : 0 < h) {p x : 𝓞 K} (hp : WithinProfile r a (2^i : ℕ) p)
    (hx : onMesh e (towerSites r J L a Y n (j+1)) (towerSide i h (j+1)) (p*x)) :
    onMesh e (towerSites r J L a Y (n+1) j) (towerSide i h j) x := by
  have hp' := hr.power (show j+1 ≤ J from hj)
  unfold towerSites at hx ⊢
  rw [pow_succ' r] at hp' hx
  rw [towerSide_succ] at hx
  rw [towerWidth_succ]
  exact (G.edges n hn.le).pull (by positivity) (towerSide_pos _ _ hh)
    hr (hr.power hj.le) hp' hp hx

end SarnakK.PrimeTransfer
