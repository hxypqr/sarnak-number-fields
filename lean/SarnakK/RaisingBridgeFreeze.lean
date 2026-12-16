module

public import SarnakK.RaisingBridgeKernelPath

/-!
# Freezing the left translation on a short subwindow

The estimate uses the right invariance of the displacement and exact
lattice invariance. Neither the size of the orbit nor that of the
integer-valued part of the rational approximant enters the bound.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open OrdinaryLaw Horizontal MvPolynomial

variable {e : Coordinates K} {p : Presentation} {M : Realization p}
    {r s D A E : ℕ} {U : NormalLine M s D}

def HorizontalWindow (U : NormalLine M s D) (e : Coordinates K) (z : 𝓞 K)
    (R : ℝ) (g : 𝓞 K → Space p.dim) : Prop :=
  ∃ q : MvPolynomial (Fin dK) ℝ, q.totalDegree ≤ s*s+s+1 ∧
    (∀ n, U.χ (M.law.coord.symm (g n)) = eval (rawTime e n) q) ∧
    ∃ d : ℕ, 0 < d ∧ d ≤ D ∧
      Horizontal.Relation s (fun x => eval x q) (Metric.closedBall (rawTime e z) R) d D

theorem NormalLine.window (U : NormalLine M s D) {z : 𝓞 K} {R : ℝ}
    {g : Fin p.dim → MvPolynomial (Fin dK) ℝ} (hg : ∀ i, (g i).totalDegree ≤ s)
    {d : ℕ} (hd : 0 < d) (hd' : d ≤ D)
    (h : Horizontal.Relation s (fun x => U.χ (M.law.coord.symm (coords g x)))
      (Metric.closedBall (rawTime e z) R) d D) :
    HorizontalWindow U e z R (fun n => coords g (rawTime e n)) := by
  refine ⟨bind₁ g U.form,(U.eval_degree hg).trans (by omega),
    fun n => (U.eval_at g _).symm,d,hd,hd',?_⟩
  simpa only [U.eval_at] using h

namespace KernelModel

variable (V : KernelModel U r A E)

theorem frozen_error (hM : NilSize M s D) {F : Space p.dim → ℂ}
    (hF : p.chart.Observable p.L F)
    (g : 𝓞 K → Space p.dim) (l h : MvPolynomial (Fin dK) ℝ)
    (n : 𝓞 K) (t : ℝ)
    (he : U.χ (M.law.coord.symm (g n)) =
      eval (rawTime e n) l + eval (rawTime e n) h)
    (hz : ∃ m : ℤ, eval (rawTime e n) h = m)
    (ht : |eval (rawTime e n) l - t| ≤ 1) :
    ‖F (g n) - V.frozen F t (V.N.law.coord (V.factored (e := e) g l h n))‖ ≤
      D * |eval (rawTime e n) l - t| := by
  let x := M.law.coord.symm (g n)
  let a := eval (rawTime e n) l
  let b := eval (rawTime e n) h
  let y := V.factored (e := e) g l h n
  have hrec : V.lift y = (U.u a)⁻¹ * x * (U.u b)⁻¹ := V.recover _ (U.between he)
  have hmem : (U.u b)⁻¹ ∈ M.lattice := by
    obtain ⟨m,hm⟩ := hz
    unfold b
    rw [hm]
    exact M.lattice.inv_mem (U.integral m)
  have hval : F (g n) = F (M.law.coord (U.u a * V.lift y)) := by
    rw [hrec,← mul_assoc,mul_inv_cancel_left,M.invariant hF hmem]
    exact congrArg F (M.law.coord.apply_symm_apply _).symm
  rw [hval,frozen,Equiv.symm_apply_apply]
  refine (hF.lip _ _).trans ?_
  change p.L * ‖p.chart.displacement (M.law.coord (U.u a * V.lift y))
    (M.law.coord (U.u t * V.lift y))‖ ≤ D * |a-t|
  rw [hM.exactAction.right,hM.displacement,← U.flow_sub]
  exact U.lip _ ht

end KernelModel

def kernelDegree (s A : ℕ) := max A ((s*s+s+1)*s*s*A)

theorem kernel_freeze (e : Coordinates K) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {p : Presentation} {M : Realization p} {r D A E : ℕ} {U : NormalLine M s D},
      KernelModel U r A E → NilSize M s D →
      ∀ {F : Space p.dim → ℂ}, p.chart.Observable p.L F →
      ∀ {g : 𝓞 K → Space p.dim}, LatticeTrajectory e s g →
      ∀ {z : 𝓞 K} {R : ℝ}, 0 < R → HorizontalWindow U e z R g →
      ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ ∃ key : 𝓞 K → Fin d,
        (∀ x y, ColourMatrix.reduceLabel K d x = ColourMatrix.reduceLabel K d y → key x = key y) ∧
        ∀ a : Fin d, ∀ I : Set (𝓞 K), (∀ x ∈ I, rawTime e x ∈ Metric.closedBall (rawTime e z) R) →
        ∀ ε : ℝ, ε ≤ 1 →
        (∀ x ∈ I, ∀ y ∈ I, C * (D+1:ℝ) / R * ‖rawTime e x - rawTime e y‖ ≤ ε) →
        ∃ f : 𝓞 K → ℂ, NilAtom e r (kernelDegree s A) E f ∧
          ∀ n ∈ I, key n = a → ‖F (g n)-f n‖ ≤ D*ε := by
  obtain ⟨C,hC,h⟩ := polynomial_lip (Fin dK) (s*s+s+1)
  refine ⟨C,hC,?_⟩
  intro p M r D A E U V hM F hF g hg z R hR hw
  obtain ⟨q,hq,hg',d,hd,hd',P,hP,hbound⟩ := hw
  refine ⟨d,hd,hd',polyResidue e P hd,polyResidue_period e P hd,?_⟩
  intro a I hI ε hε hdist
  by_cases hn : I.Nonempty
  · obtain ⟨y,hy⟩ := hn
    let l := q - shiftedPart P a
    have hs : s ≤ s*s+s+1 := by omega
    have hr := (shifted_degree hP a).trans hs
    have hl := (totalDegree_sub q (shiftedPart P a)).trans (max_le hq hr)
    have hL (x) (hx : x ∈ Metric.closedBall (rawTime e z) R) :
        |eval x l| ≤ (D:ℝ)+1 := shifted_bound a (by positivity) (hbound x hx)
    let t := eval (rawTime e y) l
    have ht : |t| ≤ (D:ℝ)+1 := hL _ (hI y hy)
    have hle : s ≤ (s*s+s+1)*s := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨_,V.frozen_atom hM hg hF ht hl hr hle,?_⟩
    intro n hn ha
    have hv : |eval (rawTime e n) l - t| ≤ ε :=
      (h l hl (rawTime e z) R (D+1:ℝ) hR (by positivity) hL
        _ (hI n hn) _ (hI y hy)).trans (hdist n hn y hy)
    have he : U.χ (M.law.coord.symm (g n)) =
        eval (rawTime e n) l + eval (rawTime e n) (shiftedPart P a) := by
      rw [hg',show l = _ from rfl,map_sub,sub_add_cancel]
    exact (V.frozen_error hM hF g l _ n t he (polyResidue_integral e P hd n ha)
      (hv.trans hε)).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  exact ⟨fun _ => 0,Or.inl ⟨0,by simp,fun _ => rfl⟩,fun n hn' => (hn ⟨n,hn'⟩).elim⟩

end SarnakK.PrimeTransfer
