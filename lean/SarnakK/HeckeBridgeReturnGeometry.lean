module

public import SarnakK.HeckeBridgeMargin
public import SarnakK.RaisingBridgeFilled
public import SarnakK.TowerThreshold

/-!
# Uniform annular geometry for every return before a jump
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

variable {e : Coordinates K} {L a b Y W : ℝ}

structure ReturnRoom (e : Coordinates K) (L a b Y : ℝ) : Prop where
  positive : 0 < Y
  margin : 1 < a
  filled : ∀ W : ℝ, 1 < W → W ≤ 3*L → Filled (annulus K (2*W) Y) (6*L) Y b
  edges : ∀ W : ℝ, 1 < W → W ≤ 3*L → ShapeEdges e a 1 (2*W) Y

theorem unit_profile (K : Type) [Field K] [NumberField K] {R : ℝ} (hR : 1 ≤ R) :
    ProfileBound (1 : InfinitePlace K → ℝ) R :=
  fun _ => ⟨inv_le_one_of_one_le₀ hR,hR⟩

theorem ReturnRoom.push (g : ReturnRoom e L a b Y) (hW : 1 < W) (hW' : W ≤ 3*L)
    {n h : ℕ} (hn : 0 < n) (hh : 0 < h) {p x : 𝓞 K} (hp : p ∈ annulus K a n)
    (hx : onMesh e (annulus K (2*W) Y) h x) :
    onMesh e (annulus K (2*(a^3*W)) Y) (n*h) (p*x) := by
  have u := unit_profile K (le_refl 1)
  have he := (g.edges W hW hW').push (r := 1) (x := x) hn hh u
    (by simpa only [one_mul] using u) (profile_one.mpr hp)
  have hv : 0 < W := zero_lt_one.trans hW
  have ha := zero_lt_one.trans g.margin
  rw [one_mul,shapeSet_one le_rfl (by positivity) g.positive.le,
    shapeSet_one le_rfl (by positivity) g.positive.le,mul_left_comm (a^3) 2] at he
  exact he hx

theorem ReturnRoom.pull (g : ReturnRoom e L a b Y) (hW : 1 < W) (hW' : W ≤ 3*L)
    {n h : ℕ} (hn : 0 < n) (hh : 0 < h) {p x : 𝓞 K} (hp : p ∈ annulus K a n)
    (hx : onMesh e (annulus K (2*W) Y) (n*h) (p*x)) :
    onMesh e (annulus K (2*(a^3*W)) Y) h x := by
  have u := unit_profile K (le_refl 1)
  have he := (g.edges W hW hW').pull (x := x) hn hh
    (unit_profile K one_le_two) u (by simpa only [one_mul] using u) (profile_one.mpr hp)
  have hv : 0 < W := zero_lt_one.trans hW
  have ha := zero_lt_one.trans g.margin
  rw [one_mul,shapeSet_one le_rfl (by positivity) g.positive.le,
    shapeSet_one le_rfl (by positivity) g.positive.le,mul_left_comm (a^3) 2] at he
  exact he hx

set_option maxHeartbeats 1100000 in
theorem return_room_rate (e : Coordinates K) (hL : 1 < L) :
    ∃ b : ℝ, 0 < b ∧ ∀ {n : ℕ → ℕ}, TowerBound n →
    TowerEventually (fun j i => ∀ Y : ℝ, gridRadius K i ≤ Y →
      ReturnRoom e L (stepMargin (marginNumber j (n j))) b Y) := by
  obtain ⟨b,hb,hf⟩ := filled_shapes e (le_refl 1) (show 1 < 6*L by linarith)
  obtain ⟨B,hB,hcap⟩ := cube_embedding_cap e
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (hf.and (eventually_gt_atTop (0:ℝ)))
  refine ⟨b,hb,?_⟩
  intro n hn
  let a (j) := stepMargin (marginNumber j (n j))
  have ha (j) : 1 < a j := stepMargin_gt _
  have hp (j) : 0 < 1-1/a j :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans (ha j))).mpr (ha j))
  have hr := (RealTowerBound.const (B*(2^3*(6*L)))).div
    (stepMargin_grid (marginNumber_rate hn)) (fun j => (hp j).le)
  apply (TowerEventually.grid K ((RealTowerBound.const Z).maximum hr)).mono
  intro j i hi Y hy
  obtain ⟨hfill,hY⟩ := hZ Y ((le_max_left _ _).trans (hi.trans hy))
  refine ⟨hY,ha j,?_,?_⟩
  · intro W hw hw'
    have h := hfill (unit_profile K (le_refl 1))
      (show 2 ≤ 2*W by linarith) (show 2*W ≤ 6*L by linarith)
    rwa [shapeSet_one le_rfl (by linarith) hY.le,one_mul] at h
  intro W hw hw'
  have hbound {T : ℝ} (h : T ≤ 2^3*(6*L)) :
      B*(1*T)/(1-1/a j) ≤ Y := by
    rw [one_mul]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hB.le) (hp j).le).trans
      ((le_max_right _ _).trans (hi.trans hy))
  exact shape_edges_at e (ha j) zero_lt_one (by linarith) hcap hY
    (hbound (by linarith))
    (hbound (mul_le_mul (pow_le_pow_left₀ (zero_lt_one.trans (ha j)).le
      (stepMargin_le _) _) (by linarith) (by linarith) (by norm_num)))

end SarnakK.Hecke
