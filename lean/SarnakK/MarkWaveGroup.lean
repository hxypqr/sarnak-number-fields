module

public import SarnakK.MarkWaveDegree

/-!
# The group of polynomial maps in graded coordinates

A filtered group is represented here by a coordinate bijection and
rational multiplication and inversion polynomials. The weighted
degree hypotheses on these polynomials imply the subgroup laws for
maps on the full ring of integers. The common degree multiplier is
arbitrary.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField MvPolynomial
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {r d n : ℕ} {I : Type}

theorem weight_factor (w : I → ℕ) (d : ℕ) (a : I →₀ ℕ) :
    Finsupp.weight (fun i => d * w i) a = d * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem graded_eval₂ {R : Type} [CommSemiring R] (ι : R →+* ℝ) {p : MvPolynomial I R}
    {w : I → ℕ} (hp : weightedTotalDegree w p ≤ n) {x : 𝓞 K → I → ℝ}
    (hx : ∀ i, (Terms.monomials e (d*w i)).Spans (fun t => x t i)) :
    (Terms.monomials e (d*n)).Spans (fun t => p.eval₂ ι (x t)) := by
  simp only [eval₂_eq]
  apply Terms.Spans.sums
  intro a ha
  apply Terms.Spans.scalar
  have h : ∑ i ∈ a.support, a i * (d*w i) ≤ d*n := by
    have h' := Nat.mul_le_mul_left d ((le_weightedTotalDegree w ha).trans hp)
    rw [← weight_factor] at h'
    simpa only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul] using h'
  exact (Terms.Spans.products a.support (fun i => (hx i).nat_power (a i))).raise h

structure GradedGroup (G : Type) [Group G] (r : ℕ) where
  coord : G ≃ Space r
  weight : Fin r → ℕ
  positive : ∀ i, 0 < weight i
  mulPoly : Fin r → MvPolynomial (Fin r ⊕ Fin r) ℚ
  invPoly : Fin r → MvPolynomial (Fin r) ℚ
  mulLaw : ∀ x y i, coord (x*y) i =
    (mulPoly i).eval₂ (algebraMap ℚ ℝ) (Sum.elim (coord x) (coord y))
  invLaw : ∀ x i, coord (x⁻¹) i = (invPoly i).eval₂ (algebraMap ℚ ℝ) (coord x)
  mulDegree : ∀ i, weightedTotalDegree (Sum.elim weight weight) (mulPoly i) ≤ weight i
  invDegree : ∀ i, weightedTotalDegree weight (invPoly i) ≤ weight i

namespace GradedGroup

variable {G : Type} [Group G] (M : GradedGroup G r)

def profile (d : ℕ) := fun i => d * M.weight i

theorem ge_degree (d : ℕ) (i : Fin r) : d ≤ M.profile d i :=
  Nat.le_mul_of_pos_right d (M.positive i)

def paths (e : Coordinates K) (d : ℕ) : Subgroup (𝓞 K → G) where
  carrier := {f | GradedPath e (M.profile d) (M.coord ∘ f)}
  one_mem' := fun i => Terms.monomial_constant e (M.profile d i) (M.coord 1 i)
  mul_mem' := by
    intro f g hf hg i
    change (Terms.monomials e (d*M.weight i)).Spans (fun t => M.coord (f t*g t) i)
    simp only [M.mulLaw]
    apply graded_eval₂ _ (M.mulDegree i)
    rintro (a|a)
    · exact hf a
    exact hg a
  inv_mem' := by
    intro f hf i
    change (Terms.monomials e (d*M.weight i)).Spans (fun t => M.coord ((f t)⁻¹) i)
    simp only [M.invLaw]
    exact graded_eval₂ _ (M.invDegree i) (x := M.coord ∘ f) hf

theorem mem_paths {f : 𝓞 K → G} :
    f ∈ M.paths e d ↔ GradedPath e (M.profile d) (M.coord ∘ f) := Iff.rfl

theorem affine {f : 𝓞 K → G} (hf : f ∈ M.paths e d)
    (p : 𝓞 K →+ 𝓞 K) (a : 𝓞 K) : (fun x => f (a+p x)) ∈ M.paths e d :=
  (M.mem_paths.mp hf).affine p a

theorem constant (e : Coordinates K) (d : ℕ) (g : G) :
    (fun _ => g) ∈ M.paths e d := fun i => Terms.monomial_constant e (M.profile d i) (M.coord g i)

theorem of_uniform {f : 𝓞 K → G} (hf : LatticeTrajectory e d (M.coord ∘ f)) :
    f ∈ M.paths e d := fun i => (hf i).raise (M.ge_degree d i)

theorem from_coords {x : 𝓞 K → Space r} (hx : GradedPath e (M.profile d) x) :
    M.coord.symm ∘ x ∈ M.paths e d := by
  rw [mem_paths,← Function.comp_assoc,Equiv.self_comp_symm,Function.id_comp]
  exact hx

end GradedGroup
end SarnakK.Malcev
