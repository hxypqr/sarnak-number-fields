module

public import SarnakK.WalkDenominator
public import SarnakK.WalkTerminal
public import SarnakK.EdgeJointError

/-!
# Inputs for simultaneous correction on any dense terminal subgraph
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open Filter NumberField PrimeTransfer Hecke ColourMatrix OrbitOrders
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


open ArchPeriod Overlap

structure TerminalData {I P : Finset (𝓞 K)}
    (G : Arcs I P) (S : Finset (𝓞 K)) (t U Q D E : ℝ) (d b n : ℕ) : Prop where
  spread : QuotientSpread G t D U
  nonneg : 0 ≤ U
  walk : ∃ ℓ, Route P S t D ℓ ∧ TerminalCost K d ℓ n (Q^(d+1)) D D E
  cost : ∀ j : Fin d, (loss (j.val+1):ℝ) * (U*S.card)^2 ≤ b
  prime : ∀ p ∈ P, b < rationalBelow p

variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U Q E : ℝ}
    {e : Coordinates K} {d r n b : ℕ}
    {A : Stage e r} {W : EdgeBook e r I P}
    {T : ℝ} {k : ℕ}

set_option maxHeartbeats 1000000 in
theorem TerminalData.finish {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    (ht : TerminalData G S t U Q D E A.d b n)
    (s : Success W A (inside G S) T k n) (hA : A.M = 1)
    (h0 : W.Valid A (inside G S) T k) (h : Network G S t)
    (hG : ∀ j : Fin A.d, Growth (allPull e A.d j) P (j.val+1) (Q^(A.d+1)))
    (hE : W.ErrorBound (inside G S) z A.d E) :
    ∃ Z ⊆ S, 1 ≤ U * Z.card ∧
      Z.card * (t * (P.card:ℝ)^2 / 2) ≤ ((inside G Z).card:ℝ) ∧
      ∃ m : ℕ, 0 < m ∧ m ≤ b^A.d ∧ ∃ R, Clean W G Z z A.d m D R := by
  obtain ⟨ℓ,hr,hc⟩ := ht.walk
  exact s.clean hA h0 h ht.spread ht.nonneg hr hG hc hE ht.cost ht.prime

end SarnakK.SimLift
