module

public import SarnakK.RaisingBridgeTowerGeometry

/-!
# Endpoint supports and monotonicity of the terminal dictionaries

The first positive level is exactly the original mesh. The top
level is contained in an ordinary scalar annulus, and the preimage
of the first level lies in the prescribed bottom window.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {r : InfinitePlace K → ℝ}
    {J H i n j h k : ℕ} {L a b Y : ℝ} (G : TowerGeometry e J H L a b Y)

theorem towerAtoms_mono (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (r : InfinitePlace K → ℝ)
    (J i h k : ℕ) (hL : 1 < L) (ha : 1 < a) (hY : 0 < Y) (j : ℕ) :
    Monotone (fun n => towerAtoms e S r J i h k L a Y n j) := by
  intro n m hnm
  cases j with
  | zero => exact Set.Subset.refl _
  | succ j =>
    refine regionCut_mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hnm) _)
    have h₀ := one_lt_two.trans_le (towerWidth_large hL ha n)
    have h₁ := towerWidth_mono hL ha hnm
    intro x hx
    obtain ⟨hu,hx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨annulus_widen (by positivity)
      (mul_le_mul_of_nonneg_left h₁ (by positivity)) hY.le hu,
      hx.widen (zero_lt_one.trans h₀) h₁⟩

include G in
theorem TowerGeometry.initial (r : InfinitePlace K → ℝ) (i h k : ℕ) :
    towerAtoms e S r J i h k L a Y 0 1 = cutMesh e S k (3*L) Y h := by
  have hL := G.wide
  have hs : shapeSet (1 : InfinitePlace K → ℝ) (2^J) (6*L) Y = annulus K (2*(3*L)) Y := by
    rw [shapeSet_one (one_le_pow₀ (by norm_num)) (by linarith) G.positive.le]
    ring_nf
  simp only [towerAtoms,towerCuts,towerSites,towerWidth,towerSide,pow_zero,
    zero_mul,add_zero,one_mul,hs]
  rfl

include G in
theorem TowerGeometry.terminal (hr : ProfileBound r 2) (hJ : 0 < J) :
    towerAtoms e S r J i h k L a Y H J ⊆
      cutMesh e S (towerCuts K k H) (2^J*(8*L)) Y (towerSide i h (J-1)) := by
  cases J with
  | zero => omega
  | succ j =>
    have hJ' := (G.filled hr H le_rfl j (Nat.le_succ j)).sub
    exact regionCut_mono hJ' le_rfl

include G in
theorem TowerGeometry.bottom (hr : ProfileBound r 2) (hn : n ≤ H)
    (hh : 0 < h) {p x : 𝓞 K} (hp : p ∈ annulus K 2 (2^i : ℕ))
    (hx : onMesh e (towerSites r J L a Y n 0) (towerSide i h 0) (p*x)) :
    x ∈ towerBase K i h L Y := by
  have hL := G.wide
  have ha := G.margin
  have hw := towerWidth_large hL ha n
  have hb := (G.edges n hn).inside (towerSide_pos i 0 hh) (hr.power (Nat.zero_le J)) hx
  rw [pow_zero,profile_one,show towerSide i h 0=h by simp [towerSide]] at hb
  have he : p*x ∈ annulus K (8*L) (h*Y) :=
    annulus_widen (by positivity) (G.room n hn) (mul_nonneg (Nat.cast_nonneg _) G.positive.le) hb
  let m := ((2^i : ℕ) : ℝ)
  have hm : 0 < m := by unfold m; positivity
  rw [show (h:ℝ)*Y=m*(h*Y/m) by field_simp] at he
  unfold towerBase
  rw [show 4*(4*L)=2*(8*L) by ring]
  exact annulus_divide (by norm_num) hm hp he

end SarnakK.PrimeTransfer
