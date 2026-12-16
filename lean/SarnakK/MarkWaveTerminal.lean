module

public import SarnakK.MarkWaveZero
public import SarnakK.TowerRanges

/-!
# The base case of comparison, with a tower threshold

One integer u controls the number of labels, the number of cutting
hyperplanes and the reciprocal accuracy. Both the short and the long
side ranges are covered. The threshold is independent of the tests,
the target space and the unique trajectory.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def meshWidth (d u : ℕ) := 8*u*3^d*u

def meshCost (d u : ℕ) := 2*u + meshWidth d u + u*(2*d*meshWidth d u)^d

theorem mesh_tower (d : ℕ) {u : ℕ → ℕ} (h : TowerBound u) :
    TowerBound (fun n => meshCost d (u n)) := by
  have hw : TowerBound (fun n => meshWidth d (u n)) :=
    (((TowerBound.const 8).mul h).mul (TowerBound.const (3^d))).mul h
  exact (((TowerBound.const 2).mul h).add hw).add
    (h.mul (((TowerBound.const (2*d)).mul hw).pow d))

def ZeroKernel (e : Coordinates K) (i u : ℕ) (P : Finset (𝓞 K))
    [∀ d, Fintype (PrimeAlphabet P d)] (N : ℕ) : Prop :=
  ∀ {X L : Type} [Fintype L] {k : ℕ} {t : ℝ}, Fintype.card L ≤ u → k ≤ u →
    (u:ℝ)⁻¹ ≤ t →
    ∀ {tests : Set (↥(cube e N) → X → ℝ)} {orbit : Set (↥(cube e N) → X)}
      {rows : ∀ d r, Set (Slice (cubeClasses e P N) d r → X)}
      {x : ↥(cube e N) → X}, x ∈ orbit → ∀ π : ↥(cube e N) → L,
      (∀ d r, ∀ y ∈ rows d r, ∀ v, y v = x v.val) →
      (∀ F ∈ tests, OnCells π k (fun v => F v (x v)) (t/8)) →
        LiftComparison (cubeClasses e P N) tests orbit rows (ratio K i) t

variable {i N u : ℕ} {P : Finset (𝓞 K)} {e : Coordinates K}

theorem zero_kernel [∀ d, Fintype (PrimeAlphabet P d)]
    (hu : 0 < u) (hN : meshCost dK u ≤ N)
    (hr : ∀ d r, Nonempty (Slice (cubeClasses e P N) d r))
    (h : GoodPartition e i (meshCost dK u) P N) : ZeroKernel e i u P N := by
  intro X L _ k t hl hk ht tests orbit rows x hx π hy hf
  have h₀ : 0 < (u:ℝ) := Nat.cast_pos.mpr hu
  have ht' := (inv_pos.mpr h₀).trans_le ht
  have hH : 0 < meshWidth dK u := by unfold meshWidth; positivity
  have hw : meshWidth dK u ≤ meshCost dK u := by unfold meshCost; omega
  have hM : 2*u ≤ meshCost dK u := by unfold meshCost; omega
  have hm : 0 < (meshCost dK u:ℝ) := Nat.cast_pos.mpr (hH.trans_le hw)
  refine h.zero (hH.trans_le (hw.trans hN)) hr hH (hw.trans hN) ht' ?_ ?_ ?_ hx π hy hf
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
    rw [inv_mul_eq_div,le_div_iff₀ h₀]
    unfold meshWidth
    exact_mod_cast Nat.mul_le_mul_right u (Nat.mul_le_mul_right (3^dK) (Nat.mul_le_mul_left 8 hk))
  · refine le_trans ?_ (div_le_div_of_nonneg_right ht (by norm_num))
    rw [div_eq_mul_inv,← mul_inv_rev]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hM)
  · exact (Nat.mul_le_mul_right _ hl).trans (Nat.le_add_left _ _)

theorem kernel_threshold (e : Coordinates K) (A : BallSupply K)
    {u : ℕ → ℕ} (hu : TowerBound u) (hp : ∀ n, 0 < u n) :
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ n i : ℕ, T n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ c : ℝ} {N : ℕ},
        A.Cell i ξ c P → 2^i*(i+1)^7 ≤ N → ZeroKernel e i (u n) P N := by
  have hM := mesh_tower dK hu
  have hm : ∀ n, 0 < meshCost dK (u n) := by intro n; have := hp n; unfold meshCost; positivity
  obtain ⟨T,hT,ht⟩ := table_tower e A hM hm
  obtain ⟨j,hj⟩ := eventually_atTop.1 (lower_rows e)
  refine ⟨_,(hT.maximum hM).maximum (TowerBound.const j),?_⟩
  intro n i hi P _ ξ c N H hN
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₁
  have h₅ : meshCost dK (u n) ≤ N := h₄.trans
    (Nat.lt_two_pow_self.le.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans hN))
  have hpt : GoodPartition e i (meshCost dK (u n)) P N := ht n i h₃ H hN
  intro X L _ k t hL hk ht tests orbit rows x hx π hy hf
  refine zero_kernel (hp n) h₅ ?_ hpt hL hk ht hx π hy hf
  intro d r
  have hn : 0 < N := (hm n).trans_le h₅
  have hv : 0 < (Fintype.card ↥(cube e N) : ℝ) := by rw [Fintype.card_coe,card_cube]; positivity
  have h₆ := hv.trans_le (hj i h₂ H hN d r)
  have h₇ := pos_of_mul_pos_right h₆ (by positivity)
  exact Fintype.card_pos_iff.mp (Nat.cast_pos.mp
    (pos_of_mul_pos_right h₇ (Nat.cast_nonneg _) : 0 < size (cubeClasses e P N) d r))

theorem kernel_range (e : Coordinates K) (A : BallSupply K)
    {u : ℕ → ℕ} (hu : TowerBound u) (hp : ∀ n, 0 < u n) :
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ n i : ℕ, T n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ c : ℝ} {h : ℕ},
        A.Cell i ξ c P → SideRange i h → ZeroKernel e i (u n) P (2^i*h) := by
  obtain ⟨T,ht,hT⟩ := kernel_threshold e A hu hp
  refine ⟨T,ht,?_⟩
  intro n i hi P _ ξ c h H hh
  refine hT n i hi H (Nat.mul_le_mul_left _ ?_)
  exact hh.2.elim And.left (fun h => (Nat.le_mul_of_pos_left _ (by positivity)).trans h)

end SarnakK.PrimeTransfer.MarkWave
