module

public import SarnakK.RowSignEquation
public import SarnakK.RowSignSplit
public import SarnakK.RowSignGrowth

/-!
# The simultaneous polynomial correction on a large terminal component
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

variable {A : Stage e r} {W : EdgeBook e r I P}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {T E : ℝ} {k : ℕ}

open OrbitOrders Closure

structure Clean (W : EdgeBook e r I P) (G : Arcs I P) (S : Finset (𝓞 K))
    (z : 𝓞 K → PolyR) (d m : ℕ) (L : ℝ) (R : 𝓞 K → PolyR) : Prop where
  degree : ∀ x, (R x).totalDegree ≤ d
  zero : ∀ x, (R x).coeff 0 = 0
  rational : ∀ x ∈ S, ∃ p : Poly, p.totalDegree ≤ d ∧ p.coeff 0 = 0 ∧
    C (m:ℝ) * R x = realPoly p
  small : ∀ x ∈ S, ∀ j : Fin d, ‖blocks d (z x - R x) j‖ ≤ L
  edge : ∀ t ∈ inside G S, realPull e t.1.2.val (R t.1.1.val) -
    realPull e t.2.2.val (R t.2.1.val) = realPoly (W.D t) - C ((W.D t).coeff 0:ℝ)

/-- Only numerical checks remain in the terminal budget. -/
structure TerminalCost (K : Type) [Field K] [NumberField K] (d ℓ n : ℕ)
    (B D L E : ℝ) : Prop where
  bound : ∀ j : Fin d, Budget (Fintype.card (Powers (Fin (Module.finrank ℚ K)) (j.val+1)))
    ℓ n B D L E

set_option maxHeartbeats 2400000 in
theorem Success.clean {B L : ℝ} {ℓ b : ℕ}
    (s : Success W A (inside G S) T k n) (hA : A.M = 1)
    (h0 : W.Valid A (inside G S) T k)
    (h : Network G S t)
    (hQ : QuotientSpread G t D U) (hU : 0 ≤ U) (hR : Route P S t D ℓ)
    (hG : ∀ j : Fin A.d, Growth (allPull e A.d j) P (j.val+1) B)
    (hC : TerminalCost K A.d ℓ n B D L E)
    (hE : W.ErrorBound (inside G S) z A.d E)
    (hcost : ∀ j : Fin A.d, (loss (j.val+1):ℝ) * (U*S.card)^2 ≤ b)
    (hprime : ∀ p ∈ P, b < rationalBelow p) :
    ∃ X ⊆ S, 1 ≤ U * X.card ∧
      X.card * (t * (P.card:ℝ)^2 / 2) ≤ ((inside G X).card:ℝ) ∧
      ∃ m : ℕ, 0 < m ∧ m ≤ b^A.d ∧ ∃ R, Clean W G X z A.d m L R := by
  have hb (j : Fin A.d) : FinalBounds (allPull e A.d j) P s.primes.prod ℓ D L
      (W.rowDefect G S z (j.val+1)) G S :=
    (hG j).finalBounds s.primes s.labels _ (hE.rows j) (by rw [s.length]; exact hC.bound j)
  obtain ⟨X,hX,h₁,h₂,m,hm,hm',w,hw,he⟩ := h.terminal hQ hU hR (allPull e A.d)
    (fun j => j.val+1) (fun j => pullMatrix_substitution e (Nat.succ_pos j.val))
    (fun j x => blocks A.d (z x) j) (fun j x => blocks A.d (s.τ x) j)
    (fun j => W.rowDefect G S z (j.val+1)) hb (s.equation hA z) b hcost hprime
  let v (x : 𝓞 K) : Blocks J ℝ A.d := fun j => w j x
  let R (x : 𝓞 K) := combine (blocks A.d (z x) - v x)
  rw [Fintype.card_fin] at hm'
  refine ⟨X,hX,h₁,h₂,m,hm,hm',R,fun _ => combine_degree _,fun _ => combine_zero _,?_,?_,?_⟩
  · intro x hx
    exact combine_integral _ (fun j => (hw j x hx).1)
  · intro x hx j
    unfold R
    rw [blocks_sub,blocks_combine,sub_sub_cancel]
    exact (hw j x hx).2
  rintro ⟨⟨x,q⟩,⟨y,p⟩⟩ hf
  obtain ⟨hxy,hx,hy⟩ := Finset.mem_filter.mp hf
  have hf' : ((x,q),(y,p)) ∈ inside G S :=
    Finset.mem_filter.mpr ⟨hxy,hX hx,hX hy⟩
  have hgo := (prime_row_edge h.row_card x y p q hxy (hX hx) (hX hy)).2.2
  refine clean_edge e p.val q.val (z x.val) (z y.val) (W.D ((x,q),(y,p)))
    (h0 _ hf').compare.level.degree (v x.val) (v y.val) ?_
  intro j
  have hh := he j x q y p hf
  rw [EdgeBook.rowDefect,hgo,EdgeBook.residual,W.at_arc] at hh
  exact hh

end SarnakK.SimLift
