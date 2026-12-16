module

public import SarnakK.RowsKCommon
public import SarnakK.MixedKMultiple

/-!
# One horizontal lifting step as a refinement of the current network
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
open Overlap OrdinaryLaw MarkGraph Filter Flatten
variable {Z P S : Finset (𝓞 K)} {E G H : Arcs Z P}

variable {e : Coordinates K} {r b m n p q : ℕ} {A : Stage e r} {i : Fin r}
    {X T U : ℝ} {D : ℕ} {x : 𝓞 K} {W : Fin (Module.finrank ℚ K) → ℝ}

/-- At exponent p the next lift may be used on any surviving network,
regardless of choices made when treating the earlier coordinates. -/
def RowStep (e : Coordinates K) (E : Arcs Z P) (X T U : ℝ) (h D s p q : ℕ) : Prop :=
  ∀ {r : ℕ} {A : Stage e r} {G : Arcs Z P} {S : Finset (𝓞 K)} {τ H₀ T₀ : ℝ}
    {z : 𝓞 K → MvPolynomial J ℝ} {b : ℕ},
    G ⊆ E → Network G S τ → 1 ≤ τ*(D:ℝ)^p → Ends G (fun x => x.val ∈ S) →
    A.h = (h:ℝ) → A.d = s → Model A S z H₀ → RawBook A G s b T₀ → 0 < b →
    1 ≤ (b:ℝ)^2*T₀ → (b:ℝ)^2*T₀ ≤ (D:ℝ)^p →
    ∀ i : Fin r, ∃ G' ⊆ G, ∃ S' ⊆ S, ∃ τ' : ℝ, Network G' S' τ' ∧
      1 ≤ τ'*(D:ℝ)^q ∧ Ends G' (fun x => x.val ∈ S') ∧ Aligned A S' b T U X D q i

open MvPolynomial

theorem fit_of_residual {s : ℕ} {z : MvPolynomial J ℝ}
    {Q : MvPolynomial J ℤ} {L B : ℝ}
    (hs : A.d = s) (he : ∀ t, eval t z = (b:ℝ)*(A.g x t).1 i)
    (hz : z.totalDegree ≤ s) (hq : Q.totalDegree ≤ s)
    (hc : ∀ a, |(C (m:ℝ)*z-realPoly Q).coeff a| ≤ L)
    (hu : ∀ u, ‖u‖ ≤ U → |(m:ℝ)*eval (chartTime e x T u) z -
        eval (chartTime e x T u) (realPoly Q) - MixedCentral.pair W u| ≤ B) :
    RowFit A i x (m*b) W T U L B := by
  refine ⟨intEval Q,⟨Q,hq.trans hs.ge,fun _ => rfl⟩,
    ⟨C (m:ℝ)*z-realPoly Q,?_,hc,?_⟩,?_⟩
  · refine (totalDegree_sub ..).trans ((max_le ?_ ((realPoly_degree Q).trans hq)).trans hs.ge)
    exact (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact hz)
  · intro t
    rw [map_sub,map_mul,eval_C,he,realPoly_eval,Nat.cast_mul,mul_assoc]
    rfl
  intro u hv
  have ht := hu u hv
  rw [he,realPoly_eval] at ht
  rw [Nat.cast_mul,mul_assoc]
  exact ht

def nextPrice (s k m p : ℕ) := p + coordLoss s k m p + 1 + coordHeight s k m p

def rowRequest (s p : ℕ) : LiftRequest := ⟨0,s,0,p⟩

def rowPlan (K : Type) [Field K] [NumberField K] (cost : LiftRequest → LiftBudget)
    (B s p : ℕ) : ℕ → ℕ
  | 0 => p
  | j+1 =>
    let q := rowPlan K cost B s p j
    let g := cost (rowRequest s q)
    nextPrice s (terminalPower K g.modulus B s) g.loss q

theorem plan_mono (K : Type) [Field K] [NumberField K]
    (cost : LiftRequest → LiftBudget) (B s p : ℕ) :
    Monotone (rowPlan K cost B s p) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [rowPlan]
  dsimp only [nextPrice]
  omega

end SarnakK.PrimeTransfer.ArchPeriod
