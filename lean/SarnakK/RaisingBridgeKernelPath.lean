module

public import SarnakK.RaisingBridgeNormalLine
public import SarnakK.RaisingBridgeResidueSplit

/-!
# Polynomial degree of the horizontal kernel orbit

Factoring out the two one-parameter paths takes place inside the group
of graded polynomial trajectories. In particular the degree loss is
independent of the coefficients of the horizontal relation.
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
    {r s D A E m n : ℕ} {U : NormalLine M s D}

theorem uniform_evaluation {ι : Type} {f : 𝓞 K → ι → ℝ}
    {P : MvPolynomial ι ℝ} (hp : P.totalDegree ≤ m)
    (hf : ∀ j, (Terms.monomials e n).Spans (fun t => f t j)) :
    (Terms.monomials e (n*m)).Spans (fun t => eval (f t) P) := by
  rw [← weightedTotalDegree_one] at hp
  apply graded_eval₂ (RingHom.id ℝ) hp (x := f)
  intro j
  simpa only [Pi.one_apply,mul_one] using hf j

theorem NormalLine.path_mem (U : NormalLine M s D) {P : MvPolynomial (Fin dK) ℝ}
    (hP : P.totalDegree ≤ m) :
    (fun t => U.u (eval (rawTime e t) P)) ∈ M.law.paths e (m*s) := by
  apply M.law.of_uniform
  intro j
  simp only [Function.comp_apply,U.path]
  exact uniform_evaluation (f := fun t _ => eval (rawTime e t) P)
    (U.power j) (fun _ => polynomial_spans e hP)

namespace KernelModel

variable (V : KernelModel U r A E)

def factored (g : 𝓞 K → Space p.dim) (l h : MvPolynomial (Fin dK) ℝ) (x : 𝓞 K) :=
  V.project ((U.u (eval (rawTime e x) l))⁻¹ * M.law.coord.symm (g x) *
    (U.u (eval (rawTime e x) h))⁻¹)

theorem factored_path (hM : NilSize M s D)
    {g : 𝓞 K → Space p.dim} (hg : LatticeTrajectory e s g)
    {l h : MvPolynomial (Fin dK) ℝ} (hl : l.totalDegree ≤ m) (hh : h.totalDegree ≤ m)
    (hle : s ≤ m*s) :
    LatticeTrajectory e (m*s*s*A) (V.N.law.coord ∘ V.factored (e := e) g l h) := by
  let f (x : 𝓞 K) := (U.u (eval (rawTime e x) l))⁻¹ * M.law.coord.symm (g x) *
    (U.u (eval (rawTime e x) h))⁻¹
  let S := M.law.paths e (m*s)
  have hmid : M.law.coord.symm ∘ g ∈ S :=
    M.law.from_coords (fun j => (hg j).raise (hle.trans (M.law.ge_degree _ _)))
  have hf : f ∈ S := S.mul_mem (S.mul_mem (S.inv_mem (U.path_mem hl)) hmid)
    (S.inv_mem (U.path_mem hh))
  have hpath : LatticeTrajectory e (m*s*s) (M.law.coord ∘ f) :=
    fun j => ((M.law.mem_paths.mp hf) j).raise (Nat.mul_le_mul_left _ (hM.weight j))
  intro j
  simp only [Function.comp_apply,factored,V.path]
  exact uniform_evaluation (f := M.law.coord ∘ f) (V.degree j) hpath

theorem frozen_atom (hM : NilSize M s D)
    {g : 𝓞 K → Space p.dim} (hg : LatticeTrajectory e s g)
    {F : Space p.dim → ℂ} (hF : p.chart.Observable p.L F)
    {t : ℝ} (ht : |t| ≤ (D:ℝ)+1)
    {l h : MvPolynomial (Fin dK) ℝ} (hl : l.totalDegree ≤ m) (hh : h.totalDegree ≤ m)
    (hle : s ≤ m*s) :
    NilAtom e r (max A (m*s*s*A)) E
      (V.frozen F t ∘ V.N.law.coord ∘ V.factored (e := e) g l h) := by
  let b : Letter := ⟨V.base,V.frozen F t,V.frozen_obs hM hF ht⟩
  exact Or.inr ⟨b,V.N,V.dim,V.size.mono (le_max_left _ _) le_rfl,_,
    fun j => ((V.factored_path hM hg hl hh hle) j).raise (le_max_right _ _),rfl⟩

end KernelModel

end SarnakK.PrimeTransfer
