module

public import SarnakK.WalkGraph
public import SarnakK.RaisingBridgeNoHorizontalDrop

/-!
# Screened overlap data for the non-horizontal branch
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


open SimLift MarkGraph OrdinaryLaw Filter Malcev
local notation "V" => mixedEmbedding.mixedSpace K


/-- The same centres and polynomials are used for horizontal screening,
the original large sum and the terminal correction. -/
def ScreenedFamily (e : Coordinates K) (A : BallSupply K)
    (P : Finset (𝓞 K)) (L X β c R C M₀ α γ : ℝ)
    (J i u H r s D t q N B m d l : ℕ) : Prop :=
  ∃ (p : Presentation) (M : Realization p), p.dim = r+1 ∧ NilSize M s D ∧
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
    k ≤ D ∧ CutWindows e x I L X H β c k ∧
    ∃ (ψ : ι → 𝓞 K → ℂ) (F : ι → Space p.dim → ℂ)
      (g : ι → Fin p.dim → MvPolynomial (Fin dK) ℝ),
      WindowPeriod ψ D ∧ (∀ j, p.chart.Observable p.L (F j)) ∧
      (∀ j i, (g j i).totalDegree ≤ s) ∧
      (∀ j, ∀ w : HorizontalForm M t (D^q), ∀ a : ℕ, 0 < a → a ≤ D^q →
        ¬ Horizontal.Relation t (fun y => w.value (M.law.coord.symm (coords (g j) y)))
          (Metric.closedBall (rawTime e (x j)) (β*H)) a (D^q:ℕ)) ∧
      let f := fun j n => F j (coords (g j) (rawTime e n))
      let v := enlargement β*H
      let Y := (X/(v:ℝ))^dK
      X^dK/(2*D:ℝ) ≤ windowTotal I L X (markedSignal A P J u) ψ f ∧
      0 < C ∧ SlideGeometry e R N ∧ 2^i ≤ (A.T (2^u)).card ∧
      SieveRoom K (2*D) (screening (r+1) t q) (2^u) H (A.T (2^u)).card C ∧
      ∃ Z : Finset (𝓞 K), ∃ idx : ↥Z → ι, Function.Injective idx ∧
        (∀ z, z.val = x (idx z) + centredOffset e (β*H)) ∧
        ∃ E, Rich Z (A.T (2^u)) E (fun z => piece I ψ f (idx z))
          v (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹ ∧
        Selectable Z (A.T (2^u)) E (fun z => piece I ψ f (idx z))
          v (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹
          (fun a => FreeLabel e M t (D^q) (x (idx a.1)) (β*H) (g (idx a.1)) a.2.val) ∧
        Joint E (α*Y) M₀ (γ*Y) (2*primeError (2^u)) (X^terminalPower K m B d) ∧
        TerminalReady E M₀ (α*Y) (2^u:ℕ) X D B m d l

end SarnakK.PrimeTransfer.ArchPeriod
