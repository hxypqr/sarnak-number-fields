module

public import SarnakK.RowSignRound
public import SarnakK.RowSignFrame
public import SarnakK.RowSignRoom

/-!
# Transport on a surviving core implies the next simultaneous correction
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

def Transport (A : Stage e r) (G : Arcs I P) (S : Finset (𝓞 K))
    {T : ℝ} (lad : Ladder A.law.scale T k) (Q C₀ L C t σ δ : ℝ) : Prop :=
  ∀ marks : 𝓞 K → Finset ℕ,
    (∀ x ∈ S, (marks x).card ≤ markCount r A.law.scale (lad.cost 51) (lad.deg 51)) →
  ∀ H ⊆ G, ∀ X, Active S H X L C t σ →
    ∀ M : 𝓞 K, ∀ hM : M ≠ 0, ∀ τ : 𝓞 K → Poly,
    FrameSetup (A.correct M hM τ) (inside H X) lad Q C₀ →
    ∃ F : Arcs I P, Symmetric F ∧
      ((inside H X \ F).card:ℝ) ≤ δ*L*(P.card:ℝ)^2 ∧
      ∃ c Z, LiftChoice (A.correct M hM τ) (inside H X) F marks c Z
        (lad.cost 51) (lad.deg 51)

omit [NumberField K] in
theorem Network.simple_inside (h : Network G S t) : Simple (inside G S) :=
  ⟨fun a b c h₁ h₂ he => h.unique a b c (Finset.mem_filter.mp h₁).1
    (Finset.mem_filter.mp h₂).1 (congrArg Subtype.val he),Symmetric.inside h.symmetric S⟩

set_option maxHeartbeats 1800000 in
theorem Network.lift {lad : Ladder A.law.scale T k}
    (h : Network G S t) (edges : EdgeData μ Λ G Y P.card C R η)
    (hY : 0 < Y) (hL : 0 < L) (hN : 0 < (P.card:ℝ)) (hcap : (I.card:ℝ) ≤ L)
    (hc : 0 < C) (hw : 0 ≤ R)
    (hr : RoundBudget L (L/Y*C) ((1/Y)*(2*η^2)*R) t σ δ n)
    (band : Band e P Q C₀) (sep : ∃ a : ℕ, A.h = (a:ℝ) ∧ SeparatedCentres I a)
    (ht : 1 ≤ T) (hvalid : W.Valid A G T k)
    (hfit : A.Fits Q C₀ (lad.cost 51) (lad.deg 51))
    (hfree : ∀ x ∈ S, A.Eligible x (lad.cost 51) (lad.deg 51))
    (hstep : Transport A G S lad Q C₀ L (L/Y*C) t σ δ) :
    ∃ H ⊆ G, Symmetric H ∧ ((G \ H).card:ℝ) ≤ (n:ℝ)*(δ*L*(P.card:ℝ)^2) ∧
      ∃ X ⊆ S, Network H X (layerDegree (L/Y*C) (t/2) σ) ∧
        Nonempty (Success W A (inside H X) T k n) := by
  obtain ⟨core,mono,reg⟩ := h.prepare edges hY hL hN hcap hc hw hr
  obtain ⟨marks,hm,hs⟩ := hfit.safe band hfree
  have hδ : 0 ≤ δ*L*(P.card:ℝ)^2 := by have := hr.rate; positivity
  obtain ⟨H,hH,hy,hcost,result⟩ := hvalid.iterate core mono h.symmetric hs
    (lad.floor A.law.pos ht 51) (lad.degree_lower _) n hδ (by
      intro H hH hy hcost M hM τ graph
      obtain ⟨act,net⟩ := reg H hH hy hcost
      exact hstep marks hm H hH _ act M hM τ
        ⟨band,net.injective,sep,ht,net.simple_inside,graph,
         fun _ hp _ hq _ ha => hfit.triples band hp hq ha⟩)
  obtain ⟨act,net⟩ := reg H hH hy hcost
  exact ⟨H,hH,hy,hcost,core H,act.subset,net,result⟩

end SarnakK.SimLift
