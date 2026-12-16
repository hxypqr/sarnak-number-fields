module

public import SarnakK.RowSignTravel
public import SarnakK.RowSignProtocol

/-!
# From repeated transport to one common-denominator correction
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


open RobustSet Frequency MeasureTheory
variable {Ω Λ : Type} [MeasurableSpace Ω] [Fintype Λ] {μ : Measure Ω}
    {Y Q L C C₀ ε σ η δ R : ℝ} {b : ℕ}
local notation "dK" => Module.finrank ℚ K

def Lifted (W : EdgeBook e r I P) (G : Arcs I P) (S : Finset (𝓞 K)) (t U D : ℝ)
    (z : 𝓞 K → PolyR) (d b : ℕ) : Prop :=
  ∃ H ⊆ G, Symmetric H ∧ ∃ X ⊆ S, 1 ≤ U * X.card ∧
    X.card * (t * (P.card:ℝ)^2 / 2) ≤ ((inside H X).card:ℝ) ∧
    ∃ m : ℕ, 0 < m ∧ m ≤ b^d ∧ ∃ R, Clean W H X z d m D R

set_option maxHeartbeats 1500000 in
theorem Network.finish {lad : Ladder A.law.scale T k}
    (h : Network G S t) (edges : EdgeData μ Λ G Y P.card C R η)
    (hY : 0 < Y) (hL : 0 < L) (hN : 0 < (P.card:ℝ)) (hcap : (I.card:ℝ) ≤ L)
    (hc : 0 < C) (hw : 0 ≤ R)
    (hr : RoundBudget L (L/Y*C) ((1/Y)*(2*η^2)*R) t σ δ n)
    (band : Band e P Q C₀) (sep : ∃ a : ℕ, A.h = (a:ℝ) ∧ SeparatedCentres I a)
    (ht : 1 ≤ T) (hvalid : W.Valid A G T k)
    (hfit : A.Fits Q C₀ (lad.cost 51) (lad.deg 51))
    (hfree : ∀ x ∈ S, A.Eligible x (lad.cost 51) (lad.deg 51))
    (hstep : Transport A G S lad Q C₀ L (L/Y*C) t σ δ)
    (initial : A.M = 1) (degree : A.d = d) (err : W.ErrorBound G z d E)
    (growth : ∀ j : Fin d, Growth (allPull e d j) P (j.val+1) (Q^(d+1)))
    (terminal : TerminalData G S (layerDegree (L/Y*C) (t/2) σ) U Q D E d b n) :
    Lifted W G S (layerDegree (L/Y*C) (t/2) σ) U D z d b := by
  subst d
  obtain ⟨H,hH,hy,_,X,hX,net,⟨success⟩⟩ := h.lift edges hY hL hN hcap hc hw hr
    band sep ht hvalid hfit hfree hstep
  have hs : inside H X ⊆ G := (Finset.filter_subset _ H).trans hH
  obtain ⟨Z,hZ,h₁,h₂,clean⟩ := (terminal.restrict hH hX).finish success initial
    (hvalid.restrict hs) net growth (err.restrict hs)
  exact ⟨H,hH,hy,Z,hZ.trans hX,h₁,h₂,clean⟩

end SarnakK.SimLift
