module

public import SarnakK.RaisingBridgeVerticalSelect
public import SarnakK.RaisingBridgeVerticalCross
public import SarnakK.RaisingBridgeNoHorizontalDrop
public import SarnakK.MarkWaveCentral

/-!
# Families with a single central direction and a common nonzero mode
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open Hecke
variable {A : BallSupply K} {P : Finset (𝓞 K)} {a b B J i u H D R : ℕ}
    {L X β c : ℝ} {e : Coordinates K}

open OrdinaryLaw

def SingleCenter {p : Presentation} (M : Realization p) (j : Fin p.dim) : Prop :=
  ∀ x, (∀ y, Commute x y) → ∀ i, i < j → M.law.coord x i = 0

def CenterCertificate {p : Presentation} (M : Realization p) (j : Fin p.dim) (D : ℕ) : Prop :=
  ¬ SingleCenter M j → ∃ x : M.G, (∀ y, Commute x y) ∧ x ∈ M.lattice ∧
    ‖M.law.coord x‖ ≤ D ∧ ∃ i, i < j ∧ M.law.coord x i ≠ 0

def VerticalFamily (e : Coordinates K) (f : 𝓞 K → ℂ)
    (L X H β c : ℝ) (r s D t F : ℕ) : Prop :=
  ∃ (p : Presentation) (M : Realization p), p.dim = r+1 ∧ NilSize M s D ∧
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
    k ≤ D ∧ CutWindows e x I L X H β c k ∧
    ∃ (ψ : ι → 𝓞 K → ℂ) (Z : ι → Space p.dim → ℂ)
      (g : ι → Fin p.dim → MvPolynomial (Fin dK) ℝ),
      WindowPeriod ψ D ∧ (∀ j, p.chart.Observable p.L (Z j)) ∧
      (∀ j i, (g j i).totalDegree ≤ s) ∧
      (∀ j, ∀ w : HorizontalForm M t F, ∀ d : ℕ, 0 < d → d ≤ F →
        ¬Horizontal.Relation t (fun y => w.value (M.law.coord.symm (coords (g j) y)))
          (Metric.closedBall (rawTime e (x j)) (β*H)) d F) ∧
      ∃ j : Fin p.dim, (∀ i, i ≤ j) ∧ SingleCenter M j ∧
      ∃ l : ℤ, l ≠ 0 ∧ l.natAbs ≤ D ∧
      (∀ i x t, Z i (M.law.coord (x*M.law.axis j t)) =
        fourier l (t : AddCircle (1:ℝ)) * Z i (M.law.coord x)) ∧
      X^dK/(2*D) ≤ windowTotal I L X f ψ (fun j n => Z j (coords (g j) (rawTime e n)))

def VerticalReduction (A : BallSupply K) (e : Coordinates K) (a b : ℕ) : Prop :=
  ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L β c : ℝ, 1 < L → 0 < β → 0 < c → ∀ r s : ℕ,
    ∃ t q N M R : ℕ, s ≤ t ∧ 0 < q ∧ 0 < N ∧ 0 < M ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^N ≤ 2^i →
        VerticalFamily e (markedSignal A P J u) L X H β c r s D t (D^q) →
        ArchWitness e (markedSignal A P J u) L X H β c (D^M) R ∨
        NilFamily e (markedSignal A P J u) L X H β c r M (D^M)

namespace VerticalLine
variable {p : Presentation} {M : Realization p} {s E : ℕ} {j : Fin p.dim}

def raise (v : VerticalLine M s D) (hd : D ≤ E) : VerticalLine M s E :=
  { v with size := v.size.mono le_rfl hd, small := v.small.trans (Nat.cast_le.mpr hd) }

theorem final_axis (h : NilSize M s D) (hd : 1 ≤ D) (hj : ∀ i, i ≤ j) :
    ∃ v : VerticalLine M s D, v.j = j ∧ ∀ t, v.line.z t = M.law.axis j t := by
  have hx : M.gen j = M.law.axis j 1 := M.law.coord.injective (by rw [h.gen,M.law.coord_axis])
  have hc (y) : Commute (M.gen j) y := by
    rw [hx]
    exact GradedGroup.axis_comm h.identity (fun i => h.sorted (hj i)) _ _
  have ht : M.gen j ∈ M.lattice := by simpa using M.axis j 1
  have hb : ‖M.law.coord (M.gen j)‖ ≤ D := by
    rw [h.gen]
    refine le_trans ?_ (Nat.one_le_cast.mpr hd)
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    by_cases hi : i = j <;> simp [hi]
  let v : VerticalLine M s D :=
    ⟨h,M.gen j,hc,ht,hb,j,fun i hi => by rw [h.gen,Pi.single_eq_of_ne hi.ne],
      1,one_ne_zero,by simp [h.gen],PowerFlow.ofPoint h _⟩
  refine ⟨v,rfl,?_⟩
  intro t
  apply M.law.coord.injective
  funext i
  rw [v.slope i (hj i),M.law.coord_axis]
  change t * M.law.coord (M.gen j) i = _
  by_cases hi : i = j <;> simp [h.gen,hi]

theorem earlier (h : NilSize M s D) (hc : CenterCertificate M j D) (hn : ¬SingleCenter M j) :
    ∃ u : VerticalLine M s D, u.j < j := by
  obtain ⟨x,hx,hi,hs,i,hij,hne⟩ := hc hn
  have hx' : x ≠ 1 := by intro h0; exact hne (by rw [h0,h.identity,Pi.zero_apply])
  obtain ⟨u,he,_⟩ := exists_of_point h x hx hi hs hx' (PowerFlow.ofPoint h x)
  refine ⟨u,lt_of_le_of_lt ?_ hij⟩
  exact le_of_not_gt fun hu => hne (he ▸ u.before _ hu)

end VerticalLine
end SarnakK.PrimeTransfer
