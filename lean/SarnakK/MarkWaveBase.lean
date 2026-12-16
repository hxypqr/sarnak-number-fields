module

public import SarnakK.MarkWaveAllowed

/-!
# Uniform base case for periodic piecewise Lipschitz tests

The orbit coordinate system, dimension, test family and period need
not be chosen when the threshold is selected. The exceptional set is
common to all tests on the fixed orbit.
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

def baseSize (d u : ℕ) := max u (labelCost d u u)

theorem base_tower (d : ℕ) {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => baseSize d (u n)) :=
  hu.maximum (label_tower d hu hu)

def BaseCase (e : Coordinates K) (i u : ℕ) (P : Finset (𝓞 K))
    [∀ d, Fintype (PrimeAlphabet P d)] (N : ℕ) : Prop :=
  ∀ {X : Type} {r : ℕ} {s : X → Fin r → ℝ},
    r ≤ u → (∀ x, ‖s x‖ ≤ 1) →
    ∀ {tests : Set (↥(cube e N) → X → ℝ)} {orbit : Set (↥(cube e N) → X)}
      {rows : ∀ d r, Set (Slice (cubeClasses e P N) d r → X)}
      {x : ↥(cube e N) → X}, x ∈ orbit →
      (∀ d r, ∀ y ∈ rows d r, ∀ v, y v = x v.val) →
      (∀ F ∈ tests, Allowed e N s u F) →
        LiftComparison (cubeClasses e P N) tests orbit rows (ratio K i) (u:ℝ)⁻¹

variable {e : Coordinates K} {i u N : ℕ} {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)]

theorem ZeroKernel.base (h : ZeroKernel e i (baseSize dK u) P N)
    (hu : 0 < u) (hN : 0 < N) : BaseCase e i u P N := by
  intro X r s hr hs tests orbit rows x hx hy hf
  let _ : Fintype (ModRing K u.factorial) :=
    @Fintype.ofFinite _ (modRing_finite K (Nat.factorial_pos _))
  have hh : u ≤ baseSize dK u := le_max_left _ _
  have hL : Fintype.card (Labels K r u) ≤ baseSize dK u := by
    rw [labels_card]
    refine le_trans ?_ (le_max_right _ _)
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by positivity) hr))
  obtain ⟨π,hπ⟩ := fixed_cells e hN hu hs x
  exact h hL hh (inv_anti₀ (Nat.cast_pos.mpr hu) (Nat.cast_le.mpr hh)) hx π hy
    (fun F hF => hπ (hf F hF))

theorem base_range (e : Coordinates K) (A : BallSupply K)
    {u : ℕ → ℕ} (hu : TowerBound u) (hp : ∀ n, 0 < u n) :
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ n i : ℕ, T n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ c : ℝ} {h : ℕ},
        A.Cell i ξ c P → SideRange i h → BaseCase e i (u n) P (2^i*h) := by
  obtain ⟨T,hT,ht⟩ := kernel_range e A (base_tower dK hu)
    (fun n => (hp n).trans_le (le_max_left _ _))
  refine ⟨T,hT,?_⟩
  intro n i hi P _ ξ c h H hh X r s hr hs tests orbit rows x hx hy hf
  exact ZeroKernel.base (ht n i hi H hh) (hp n) (Nat.mul_pos (by positivity) hh.pos) hr hs hx hy hf

end SarnakK.PrimeTransfer.MarkWave
