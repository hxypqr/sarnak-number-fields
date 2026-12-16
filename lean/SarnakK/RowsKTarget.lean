module

public import SarnakK.MixedKBundle
public import SarnakK.RowsKPass

/-!
# A fixed-rank obstruction on a marked window
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open MarkGraph OrdinaryLaw Filter Flatten

def RowTarget (e : Coordinates K) (cost : LiftRequest → LiftBudget)
    (B r s p n₀ j₀ q : ℕ) (req : Fin (r+1) → LiftRequest) : Prop :=
  ∀ (R : ArchPeriod K) (P : BallSupply K) {a b : ℕ}, 0 < a → 1 < b →
    ∀ J₀ v : ℕ, 0 < v → ∀ L R₀ C α γ d M₀ : ℝ,
    0 < L → 0 < R₀ → 0 < C → 0 < α → 0 < γ → 0 < d → 0 < M₀ →
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D j : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^n₀ ≤ 2^i → j₀ ≤ j →
      let h := v*H
      let T := X/(h:ℝ)
      let Y := T^dK
      ∀ {Z : Finset (𝓞 K)} {E G : Arcs Z (P.T (2^u))} {f : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {θ : ℝ},
      Rich Z (P.T (2^u)) E f h (2^u) N L X R₀ C θ → 0 < (P.T (2^u)).card →
      R.JointPackets E (α*Y) M₀ (γ*Y) (primeError (2^u)) X (d*X/h) j →
      (∀ i, LiftsOn e E X h D B (req i) (cost (req i))) →
      ∀ {A : Stage e r} {S : Finset (𝓞 K)} {τ H₀ T₀ : ℝ}
        {z : 𝓞 K → MvPolynomial J ℝ} {m : ℕ},
      G ⊆ E → Network G S τ → 1 ≤ τ*(D:ℝ)^p → Ends G (fun x => x.val ∈ S) →
      A.h = (h:ℝ) → A.d = s → A.law.B ≠ 0 → A.law.scale ≤ (D:ℝ)^p →
      Model A S z H₀ → RawBook A G s m T₀ → 0 < m → m ≤ D^p →
      1 ≤ T₀ → T₀ ≤ (D:ℝ)^p →
      ∃ n : ℕ, 0 < n ∧ n ≤ D^q ∧ RowRelation A S n ((D:ℝ)^q)

def FixedRows (e : Coordinates K) (cost : LiftRequest → LiftBudget)
    (B r s p : ℕ) : Prop :=
  ∃ (n₀ j₀ q : ℕ) (req : Fin (r+1) → LiftRequest), RowTarget e cost B r s p n₀ j₀ q req

end SarnakK.PrimeTransfer.ArchPeriod
