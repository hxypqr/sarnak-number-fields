module

public import SarnakK.EdgeAllTerminal
public import SarnakK.RaisingBridgeCenterLift

/-!
# A screened graph carrying one nonzero vertical frequency and simultaneous lifting bounds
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



/- All exponents in the specified finite range use the very same graph and
joint estimate. Its spectral cutoff can be lowered separately for each lift. -/
set_option maxHeartbeats 1800000 in
theorem all_walk_graph (A : BallSupply K) (a b B J : ℕ) (hb : 32 ≤ b)
    {α γ M : ℝ} (ha : 0 < α) (hg : 0 < γ) (hM : 0 < M) (C : ℝ) (w : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D : ℕ}, MarkedWindow a b B J i u H X →
      i+1 ≤ D → D^(1+(w+1)*2+1) ≤ 2^i →
      ∀ {Z : Finset (𝓞 K)} {F : Arcs Z (A.T (2^u))} {f : ↥Z → 𝓞 K → ℂ}
        {H' N : ℕ} {L R θ : ℝ},
        0 < H' → Rich Z (A.T (2^u)) F f H' (2^u) N L X R C θ →
        Joint F (α*(X/H')^dK) M (γ*(X/H')^dK)
          (2*primeError (2^u)) (X^lastPower K B w) →
        AllTerminal F M α γ (2^u) X ((X/H')^dK) D B w := by
  have hv : ∀ᶠ X : ℝ in atTop, ∀ m, m ≤ w → ∀ d, d ≤ w → ∀ l, l ≤ w →
      ∀ {i u H D : ℕ}, MarkedWindow a b B J i u H X →
      i+1 ≤ D → D^(1+(l+1)*2+1) ≤ 2^i →
      ∀ {Z : Finset (𝓞 K)} {F : Arcs Z (A.T (2^u))} {f : ↥Z → 𝓞 K → ℂ}
        {H' N : ℕ} {L R θ : ℝ},
        0 < H' → Rich Z (A.T (2^u)) F f H' (2^u) N L X R C θ →
        Joint F (α*(X/H')^dK) M (γ*(X/H')^dK)
          (2*primeError (2^u)) (X^terminalPower K (max (dK+1) m) B d) →
        TerminalReady F M (α*(X/H')^dK) (2^u:ℕ) X D B (max (dK+1) m) d l := by
    apply eventually_up_to
    intro m _
    apply eventually_up_to
    intro d _
    apply eventually_up_to
    intro l _
    exact walk_graph A a b B J hb ha hg hM C _ d l (le_max_left _ _)
  filter_upwards [hv,eventually_ge_atTop 1] with X hw hX
  intro i u H D hwin hi hpow Z F f H' N L R θ hH hF hj m d l hm hm' hd hl
  have hjoint := hj.lower (pow_le_pow_right₀ hX (lastPower_ge (B:=B) K hm' hd))
  refine ⟨hjoint,?_⟩
  have hv' := hw m hm' d hd l hl hwin hi
  rw [max_eq_right hm] at hv'
  intro G S t E n hG hS ht hE hE' hn
  exact hv' ((Nat.pow_le_pow_right (by omega : 0 < D)
    (by omega : 1+(l+1)*2+1 ≤ 1+(w+1)*2+1)).trans hpow) hH hF hjoint hG hS ht hE hE' hn

/-- The frequency, final axis, trajectories and the screened edge labels
belong to one realization, even when the lifts use different degrees. -/
def VerticalScreenedFamily (e : Coordinates K) (A : BallSupply K)
    (P : Finset (𝓞 K)) (L X β c R C M₀ α γ : ℝ)
    (J i u H r s D t q N B w : ℕ) : Prop :=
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
      ∃ j : Fin p.dim, (∀ i, i ≤ j) ∧ SingleCenter M j ∧
      ∃ l : ℤ, l ≠ 0 ∧ l.natAbs ≤ D ∧
      (∀ i x t, F i (M.law.coord (x*M.law.axis j t)) =
        fourier l (t : AddCircle (1:ℝ)) * F i (M.law.coord x)) ∧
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
        AllTerminal E M₀ α γ (2^u) X Y D B w

/-- A reduction only for screened graphs. The number of positive
degrees and the polynomial cost exponent can be chosen after the
volume and expansion constants are known. -/
def VerticalScreenedReduction (A : BallSupply K) (e : Coordinates K) (a b : ℕ) : Prop :=
  ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L β c : ℝ, 1 < L → 0 < β → 0 < c → ∀ r s : ℕ,
    ∃ t q : ℕ, s ≤ t ∧ 0 < q ∧
    ∀ R C M₀ α γ : ℝ, ∀ N : ℕ, 0 < M₀ → 0 < α → 0 < γ →
    ∃ W n M T : ℕ, dK+1 ≤ W ∧ 0 < n ∧ 0 < M ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^n ≤ 2^i →
        VerticalScreenedFamily e A P L X β c R C M₀ α γ J i u H r s D t q N B W →
        ArchWitness e (markedSignal A P J u) L X H β c (D^M) T ∨
        NilFamily e (markedSignal A P J u) L X H β c r M (D^M)

set_option maxHeartbeats 2800000 in
theorem VerticalScreenedReduction.vertical (hK : Hypothesis K) (hn : NormAlternative K)
    (hg : ConductorEstimate K) {U A : BallSupply K}
    (hin : Metric.ball (1:V) A.r ⊆ Metric.ball (1:V) (U.r/2))
    (hA : ThinBall A) {e : Coordinates K} {a b : ℕ} (ha : 0 < a) (hb : 32 ≤ b)
    (h : VerticalScreenedReduction A e a b) : VerticalReduction A e a b := by
  intro B hB J hJ L β c hL hβ hc r s
  obtain ⟨t,q,ht,hq,hs⟩ := h B hB J hJ L β c hL hβ hc r s
  obtain ⟨R,C,M₀,α,γ,N,n₀,hn₀,hM₀,hα,hγ,hg₀⟩ :=
    screened_graph (e:=e) hK hn hg hin hA ha hb (by omega : 0 < J)
      hL hβ hc B (r+1) s t q
  obtain ⟨W,n,M,T,_,hn',hM,hw⟩ := hs R C M₀ α γ N hM₀ hα hγ
  let j := lastPower K B W
  let k := n₀+n+(1+(W+1)*2+1)
  refine ⟨t,q,k,M,T,ht,hq,by unfold k; omega,hM,?_⟩
  filter_upwards [hw,hg₀ j,all_walk_graph A a b B J hb hα hγ hM₀ C W] with X hr hf hv
  intro i u H w grid P hp hmass D hd hpow hnone
  have hd' (v : ℕ) (hh : v ≤ k) := (Nat.pow_le_pow_right
    (by omega : 0 < D) hh).trans hpow
  apply hr w grid P hp hmass D hd (hd' n (by unfold k; omega))
  obtain ⟨p,𝓜,hdim,hsize,ι,hι,x,I,a',ha',hW,ψ,F,g,hψ,hF,hg',hno,j₀,hj,hsc,ℓ,hℓ,hℓ',hfreq,htotal⟩ := hnone
  obtain ⟨hC,hN,hP,hroom,Z,idx,hidx,hz,E,hE,hsel,hjoint⟩ :=
    hf w grid P hp hmass D hd (hd' n₀ (by unfold k; omega)) hdim hsize ha' hW
      hψ hF hg' hno htotal
  have hH : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) w.side_lower
  refine ⟨p,𝓜,hdim,hsize,ι,hι,x,I,a',ha',hW,ψ,F,g,hψ,hF,hg',hno,
    j₀,hj,hsc,ℓ,hℓ,hℓ',hfreq,htotal,hC,hN,hP,hroom,Z,idx,hidx,hz,E,hE,hsel,?_⟩
  exact hv w hd (hd' _ (by unfold k; omega))
    (Nat.mul_pos (enlargement_pos _) (Nat.cast_pos.mp hH)) hE hjoint

end SarnakK.PrimeTransfer.ArchPeriod
