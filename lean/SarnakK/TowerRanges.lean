module

public import SarnakK.MarkWaveCells
public import SarnakK.HeckeBridgeSupplyCells

/-!
# The two side length ranges for directional approximation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}


/-- At the bottom the side is polynomial in the logarithm of the prime
scale. On every higher layer the side contains at least one full prime
factor as well. -/
def SideRange (i h : ℕ) : Prop :=
  (∃ m : ℕ, h = 2^m) ∧
  (((i+1)^7 ≤ h ∧ h ≤ (i+1)^19) ∨ 2^i*(i+1)^7 ≤ h)

theorem SideRange.pos {i h : ℕ} (h₀ : SideRange i h) : 0 < h := by
  obtain ⟨m,rfl⟩ := h₀.1
  positivity

theorem SideRange.layer {i h : ℕ} (hpow : ∃ m : ℕ, h = 2^m)
    (hl : (i+1)^7 ≤ h) (hu : h ≤ (i+1)^19) (j : ℕ) :
    SideRange i (towerSide i h j) := by
  refine ⟨?_,?_⟩
  · obtain ⟨m,rfl⟩ := hpow
    exact ⟨i*j+m,by rw [towerSide,pow_add,pow_mul]⟩
  cases j with
  | zero => exact Or.inl (by simpa [towerSide] using And.intro hl hu)
  | succ j =>
    exact Or.inr (Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero j) _) hl)

def RangeRows (A : BallSupply K) (e : Coordinates K) (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ n i : ℕ, T n ≤ i →
      ∀ k : ℕ, 2*dK ≤ k → k ≤ u n →
        ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ},
          A.Cell i ξ (u n : ℝ)⁻¹ P → SideRange i h →
          RowTests e S k P (2^i*h) (u n : ℝ)⁻¹ (ratio K i) (C*u n)

theorem RangeRows.cellRows (hr : RangeRows A e S) : CellRows A e S := by
  intro C hC J u hu hp
  obtain ⟨T,hT,h⟩ := hr C hC u hu hp
  refine ⟨T,hT,?_⟩
  intro n i hi j _ k hk hku P inst ξ H hc hd hl hh
  rw [towerSide_succ]
  exact h n i hi k hk hku hc (SideRange.layer hd hl hh j)

end SarnakK.PrimeTransfer.MarkWave
