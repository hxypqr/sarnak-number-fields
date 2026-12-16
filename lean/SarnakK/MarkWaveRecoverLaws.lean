module

public import SarnakK.MarkWaveRecoverDegree
public import SarnakK.MarkWaveSubgroupModel

/-!
# The group law and every subgroup embedding respect the filtration

The path subgroups provide all the constraints on the weights. No
extra hypothesis on the multiplication and inversion polynomials is
needed here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open MvPolynomial NumberField Malcev Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {d k s b : ℕ}

namespace PolynomialSpace

variable (X : PolynomialSpace e)

theorem recover {p : MvPolynomial X.I ℚ}
    (h : ∀ f ∈ X.paths,
      (Terms.monomials e d).Spans (fun v => p.eval₂ (algebraMap ℚ ℝ) (X.coord (f v)))) :
    weightedTotalDegree X.degree p ≤ d := by
  apply recover_degree (e := e)
  intro x hx
  let f (v) := X.coord.symm (x v)
  have hf : f ∈ X.paths := by
    rw [X.graded]
    simpa only [f,Equiv.apply_symm_apply] using hx
  simpa only [f,Equiv.apply_symm_apply] using h f hf

theorem inverse_degree (i : X.I) {p : MvPolynomial X.I ℚ}
    (h : ∀ x, X.coord (x⁻¹) i = p.eval₂ (algebraMap ℚ ℝ) (X.coord x)) :
    weightedTotalDegree X.degree p ≤ X.degree i := by
  apply X.recover
  intro f hf
  simp only [← h]
  exact (X.graded _).mp (X.paths.inv_mem hf) i

theorem product_degree (i : X.I) {p : MvPolynomial (X.I ⊕ X.I) ℚ}
    (h : ∀ x y, X.coord (x*y) i =
      p.eval₂ (algebraMap ℚ ℝ) (Sum.elim (X.coord x) (X.coord y))) :
    weightedTotalDegree (Sum.elim X.degree X.degree) p ≤ X.degree i := by
  apply (X.product X).recover (p := p)
  intro f hf
  obtain ⟨ha,hb⟩ := hf
  change (Terms.monomials e _).Spans (fun v =>
    p.eval₂ (algebraMap ℚ ℝ) (Sum.elim (X.coord (f v).1) (X.coord (f v).2)))
  simp only [← h]
  exact (X.graded _).mp (X.paths.mul_mem ha hb) i

theorem inclusion_degree (Y : PolynomialSpace e) (ι : X.G → Y.G)
    (hm : ∀ f ∈ X.paths, ι ∘ f ∈ Y.paths) (i : Y.I) {p : MvPolynomial X.I ℚ}
    (h : ∀ x, Y.coord (ι x) i = p.eval₂ (algebraMap ℚ ℝ) (X.coord x)) :
    weightedTotalDegree X.degree p ≤ Y.degree i := by
  apply X.recover
  intro f hf
  simp only [← h]
  exact (Y.graded _).mp (hm f hf) i

end PolynomialSpace

namespace Lifting.Bundle.Flag

variable {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {F : Flag e S d k s}

theorem Arithmetic.graded_formula (h : F.Arithmetic) (i : F.space.I) :
    (∃ p, PolySize s k p ∧ weightedTotalDegree F.space.degree p ≤ F.space.degree i ∧
      ∀ x, F.space.coord (x⁻¹) i = p.eval₂ (algebraMap ℚ ℝ) (F.space.coord x)) ∧
    (∃ p, PolySize s k p ∧ weightedTotalDegree (Sum.elim F.space.degree F.space.degree) p ≤
      F.space.degree i ∧ ∀ x y, F.space.coord (x*y) i =
        p.eval₂ (algebraMap ℚ ℝ) (Sum.elim (F.space.coord x) (F.space.coord y))) := by
  obtain ⟨⟨p,hp,ha⟩,⟨q,hq,hb⟩⟩ := h.law.formula i
  exact ⟨⟨p,hp,F.space.inverse_degree i ha,ha⟩,⟨q,hq,F.space.product_degree i hb,hb⟩⟩

theorem SubgroupModel.embedding (y : SubgroupModel F b) (i : F.space.I) :
    ∃ p, PolySize s b p ∧ weightedTotalDegree y.V.space.degree p ≤ F.space.degree i ∧
      ∀ x, F.space.coord (y.ι x) i =
        p.eval₂ (algebraMap ℚ ℝ) (y.V.space.coord x) := by
  obtain ⟨p,hp,he⟩ := y.graded_ι i
  exact ⟨p,hp,y.V.space.inclusion_degree F.space y.ι y.inc.paths i he,he⟩

end Lifting.Bundle.Flag
end SarnakK.PrimeTransfer.MarkWave
