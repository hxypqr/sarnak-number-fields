module

public import SarnakK.PhaseKComparisons
public import SarnakK.KaiKBoxScalar
public import SarnakK.PhaseKCubeRoom

/-!
# Reducing comparison windows to a two-step obstruction and Weyl on cubes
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




open Flatten MixedCentral

open MarkWave
/-- Only the noncommutative case remains in this comparison condition. -/
def NonabelianComparisons {κ : Type} (requests : κ → LiftRequest) (costs : κ → LiftBudget)
    (u₂ d₂ k₂ : ℕ) (T₀ : ArchPeriod K) (e : Coordinates K) (A : BallSupply K)
    (P : Finset (𝓞 K)) (L X β c R C M₀ α γ d : ℝ)
    (J i u H r s D t q N B w : ℕ) : Prop :=
  ∀ (p : Presentation) (M : Realization p), p.dim = r+1 → NilSize M s D →
    ∀ (ι : Type) [Fintype ι] (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
    k ≤ D → CutWindows e x I L X H β c k →
    ∀ (ψ : ι → 𝓞 K → ℂ) (F : ι → Space p.dim → ℂ)
      (g : ι → Fin p.dim → MvPolynomial (Fin dK) ℝ),
      WindowPeriod ψ D → (∀ j, p.chart.Observable p.L (F j)) →
      (∀ j i, (g j i).totalDegree ≤ s) →
      (∀ j, ∀ w : HorizontalForm M t (D^q), ∀ a : ℕ, 0 < a → a ≤ D^q →
        ¬ Horizontal.Relation t (fun y => w.value (M.law.coord.symm (coords (g j) y)))
          (Metric.closedBall (rawTime e (x j)) (β*H)) a (D^q:ℕ)) →
      ∀ j : Fin p.dim, (∀ i, i ≤ j) → SingleCenter M j →
      ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ D →
      (∀ i x t, F i (M.law.coord (x*M.law.axis j t)) =
        fourier l (t : AddCircle (1:ℝ)) * F i (M.law.coord x)) →
      let f := fun j n => F j (coords (g j) (rawTime e n))
      let v := enlargement β*H
      let Y := (X/(v:ℝ))^dK
      (∀ j, (H:ℝ)^dK/(D:ℝ)^2 ≤ vertexWeight I L X (markedSignal A P J u) ψ f j) →
      X^dK/(2*D:ℝ) ≤ windowTotal I L X (markedSignal A P J u) ψ f →
      0 < C → SlideGeometry e R N → 2^i ≤ (A.T (2^u)).card →
      SieveRoom K (2*D) (screening (r+1) t q) (2^u) H (A.T (2^u)).card C →
      ∀ Z : Finset (𝓞 K), ∀ idx : ↥Z → ι, Function.Injective idx →
        (∀ z, z.val = x (idx z) + centredOffset e (β*H)) →
        ∀ E : Arcs Z (A.T (2^u)), Rich Z (A.T (2^u)) E (fun z => piece I ψ f (idx z))
          v (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹ →
        Selectable Z (A.T (2^u)) E (fun z => piece I ψ f (idx z))
          v (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹
          (fun a => FreeLabel e M t (D^q) (x (idx a.1)) (β*H) (g (idx a.1)) a.2.val) →
        AllTerminal E M₀ α γ (2^u) X Y D B w →
        T₀.JointPackets E (α*Y) M₀ (γ*Y) (primeError (2^u)) X (d*X/v)
          (lastPower K B w+w+2) →
        (∀ j, LiftsOn e E X v D B (requests j) (costs j)) →
        ¬ (∀ x y : M.G, Commute x y) →
        CentralRows M e E x g X (X/v) (α*Y) (β*H) D (r+1) k₂ u₂ d₂ t

def NonabelianReduction (A : BallSupply K) (e : Coordinates K) (a b : ℕ) : Prop :=
  ∀ cost : LiftRequest → LiftBudget, ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L β c : ℝ, 1 < L → 0 < β → 0 < c → ∀ r s : ℕ,
    ∃ t q : ℕ, s ≤ t ∧ 0 < q ∧
    ∃ T₀ : ArchPeriod K, (2*L*4)^2 < Real.exp T₀.step ∧
    ∀ R C M₀ α γ d : ℝ, ∀ N : ℕ, 0 < M₀ → 0 < α → 0 < γ → 0 < d →
    0 < C → SlideGeometry e R N →
    ∃ (κ : Type) (_ : Fintype κ) (requests : κ → LiftRequest),
    ∃ u₂ d₂ k₂ w₀ : ℕ, 0 < u₂ ∧
      rowPower (r+1) u₂ d₂ ≤ q ∧ ∀ W ≥ w₀,
    ∃ n : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^n ≤ 2^i →
        NonabelianComparisons requests (cost ∘ requests) u₂ d₂ k₂ T₀ e A P L X β c R C M₀ α γ d J i u H r s D t q N B W



set_option maxHeartbeats 2800000 in
theorem NonabelianReduction.comparisons {A : BallSupply K} {e : Coordinates K} {a b : ℕ}
    (ha : 0 < a) (hb : 1 < b) (hw : ∀ s, CubeWeyl e s)
    (h : NonabelianReduction A e a b) : ComparisonReduction A e a b := by
  intro cost B hB J hJ L β c hL hβ hc r s
  obtain ⟨t,q,ht,hq,T₀,hT₀,hs⟩ := h cost B hB J hJ L β c hL hβ hc r s
  refine ⟨t,q,ht,hq,T₀,hT₀,?_⟩
  intro R C M₀ α γ d N hM₀ hα hγ hd hC hroom A₀ hA₀
  obtain ⟨κ,inst,req,u₂,d₂,k₂,w₀,hu₂,hq',hr⟩ :=
    hs R C M₀ α γ d N hM₀ hα hγ hd hC hroom
  obtain ⟨u',p',hcomp⟩ := Rich.scalar_edge e (hw s)
  let req' : Unit ⊕ κ → LiftRequest := Sum.elim (fun _ => scalarRequest s p') req
  have hL' : 0 < L := by linarith
  obtain ⟨u₁,d₁,k₁,hu₁,hjet⟩ :=
    jets_from_edges e A ha hb B J (enlargement β) (enlargement_pos _)
      (by linarith : 0 < 2*L) hroom.pos hC α A₀ s p' (cost (scalarRequest s p'))
  refine ⟨Unit ⊕ κ,inferInstance,req',u₁,d₁,k₁,u₂,d₂,k₂,w₀,hu₁,hu₂,hq',?_⟩
  intro W hW
  obtain ⟨n,h₀⟩ := hr W hW
  let n' := n+u'+u₁
  refine ⟨n',?_⟩
  filter_upwards [h₀,hjet,cube_room ha hb B J _ (enlargement_pos β) u' hL' R _ hcomp]
    with X hx hj hcube
  intro i u H w grid P hp hmass D hi hpow
  have he (v : ℕ) (hv : v ≤ n') :=
    (Nat.pow_le_pow_right (by omega : 0 < D) hv).trans hpow
  intro p M hdim hsize ι hi' x I k hk hcut ψ F g hψ hF hg hno j hj' hsc l hl hl' hfreq
    f v Y hvert htot hC' hN hP hsieve Z idx hidx hz E hE hsel htm hpacket hlifts
  by_cases hcomm : ∀ x y : M.G, Commute x y
  · obtain ⟨hedge,hH,hD,hx'⟩ := hcube w hi (he _ (by unfold n'; omega))
    have ha' := hedge (o:=l) (A:=A) (idx:=idx) hsize hF hg hj' hsc hcomm hfreq hk hcut hψ
      hL' hβ.le (by positivity) hH hroom hD hx' hz hE
    refine .inl ⟨hcomm,hj w hi (he _ (by unfold n'; omega))
      (clear:=fun a => FreeLabel e M t (D^q) (x (idx a.1)) (β*H) (g (idx a.1)) a.2.val)
      hE (@hsel) ?_
      (fun a ha _ _ _ => ha' a ha) (hlifts (.inl ()))⟩
    intro z
    exact (MvPolynomial.totalDegree_mul ..).trans
      (by rw [MvPolynomial.totalDegree_C,zero_add]; exact hg _ _)
  exact .inr (hx w grid P hp hmass D hi (he n (by unfold n'; omega))
    p M hdim hsize ι x I k hk hcut ψ F g hψ hF hg hno j hj' hsc l hl hl' hfreq
    hvert htot hC' hN hP hsieve Z idx hidx hz E hE hsel htm hpacket
    (fun j => hlifts (.inr j)) hcomm)

end SarnakK.PrimeTransfer.ArchPeriod
