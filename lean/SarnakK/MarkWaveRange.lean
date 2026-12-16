module

public import SarnakK.MarkWaveRanks

/-!
# Quantitative inputs to the directional approximation theorem

The witness alphabet and detection level are chosen before the prime
scale. Positive dimensional lifting uses the same uniform statement
for both ranges of side lengths.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def RangeProbe (A : BallSupply K) (e : Coordinates K) (T : Finset Letter) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ U : ℕ → Finset Letter, ∃ v t : ℕ → ℕ, ∃ τ : ℕ → ℝ,
      TowerBound v ∧ TowerBound t ∧ (∀ n, 0 < τ n) ∧ RealTowerBound (fun n => (τ n)⁻¹) ∧
      (∀ n, ∀ b ∈ U n, SmallLetter b (v n)) ∧
      ∀ n i : ℕ, t n ≤ i → ∀ k : ℕ, 2*dK ≤ k → k ≤ u n →
        ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ},
          A.Cell i ξ (u n : ℝ)⁻¹ P → SideRange i h →
          DetectRows (cubeClasses e P (2^i*h)) (cutRows e (latticeWaves e T) k P (2^i*h))
            (latticeProbes e (U n) (2^i*h)) (u n:ℝ)⁻¹ (τ n) (ratio K i) (C*u n)

def LetterRange (A : BallSupply K) (e : Coordinates K) (b : Letter) : Prop :=
  ∀ v : ℕ → ℕ, TowerBound v → (∀ n, 0 < v n) →
    ∃ t : ℕ → ℕ, TowerBound t ∧ ∀ n i : ℕ, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ},
        A.Cell i ξ (v n : ℝ)⁻¹ P → SideRange i h →
        ∀ {k m : ℕ}, k ≤ v n → ∀ {U : Finset Letter}, (∀ a ∈ U, SmallLetter a (v n)) →
        ∀ (z : Fin m → Witness e U) (hm : 0 < m), m ≤ v n →
        ((Fibre.letter e b).problem k P (Witness.track z hm (2^i*h))).comparison
          (ratio K i) (v n:ℝ)⁻¹

def RangeProbeWhere (A : BallSupply K) (e : Coordinates K) (T : Finset Letter)
    (Φ : Finset Letter → ℕ → Prop) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ U : ℕ → Finset Letter, ∃ v t : ℕ → ℕ, ∃ τ : ℕ → ℝ,
      TowerBound v ∧ TowerBound t ∧ (∀ n, 0 < τ n) ∧ RealTowerBound (fun n => (τ n)⁻¹) ∧
      (∀ n, ∀ b ∈ U n, SmallLetter b (v n)) ∧ (∀ n, ∃ w ≤ v n, Φ (U n) w) ∧
      ∀ n i : ℕ, t n ≤ i → ∀ k : ℕ, 2*dK ≤ k → k ≤ u n →
        ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ},
          A.Cell i ξ (u n : ℝ)⁻¹ P → SideRange i h →
          DetectRows (cubeClasses e P (2^i*h)) (cutRows e (latticeWaves e T) k P (2^i*h))
            (latticeProbes e (U n) (2^i*h)) (u n:ℝ)⁻¹ (τ n) (ratio K i) (C*u n)

def LetterRangeWhere (A : BallSupply K) (e : Coordinates K) (b : Letter)
    (Φ : Finset Letter → ℕ → Prop) : Prop :=
  ∀ v : ℕ → ℕ, TowerBound v → (∀ n, 0 < v n) →
    ∃ t : ℕ → ℕ, TowerBound t ∧ ∀ n i : ℕ, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ},
        A.Cell i ξ (v n : ℝ)⁻¹ P → SideRange i h →
        ∀ {k m : ℕ}, k ≤ v n → ∀ {U : Finset Letter}, (∀ a ∈ U, SmallLetter a (v n)) →
        (∃ w ≤ v n, Φ U w) →
        ∀ (z : Fin m → Witness e U) (hm : 0 < m), m ≤ v n →
        ((Fibre.letter e b).problem k P (Witness.track z hm (2^i*h))).comparison
          (ratio K i) (v n:ℝ)⁻¹

theorem alphabet_bound (T : Finset Letter) : ∃ u, ∀ b ∈ T, SmallLetter b u := by
  choose f hf using Letter.bounded
  exact ⟨T.sup f,fun b hb => (hf b).mono (Finset.le_sup hb)⟩

theorem allowance_bound (T : Finset Letter) (C : ℝ) {u : ℕ → ℕ} {τ : ℕ → ℝ}
    (hu : TowerBound u) (ht : ∀ n, 0 < τ n) (hτ : RealTowerBound (fun n => (τ n)⁻¹)) :
    RealTowerBound (fun n => (allowance T (τ n) (C * u n))⁻¹) := by
  have hr : RealTowerBound (fun n => (u n:ℝ)) := ⟨u,hu,fun _ => le_rfl⟩
  have h₁ := (RealTowerBound.const (8*C*(T.card+1:ℝ))).mul hr (fun n => Nat.cast_nonneg _)
  refine (h₁.mul hτ (fun n => (inv_pos.mpr (ht n)).le)).mono fun n => ?_
  rw [allowance,inv_div,div_eq_mul_inv]
  exact le_of_eq (by ring)

end SarnakK.PrimeTransfer.MarkWave
