module

public import SarnakK.DetectKInitial

/-! # Embedding an ordinary path into one lattice direction -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators


open Polynomial PowerPath Interpolation
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M : ℕ} {A : X.CentralData s M}
    {f g : ℕ → X.G} {u v : X.I → ℝ}


open Horizontal

local notation "dK" => Module.finrank ℚ K

theorem coordinate_power (e : Coordinates K) (j : Fin dK) (n : ℕ) :
    (Terms.monomials e n).Spans (fun x => (e x j:ℝ)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Terms.monomial_constant e 0 1
  | succ n ih =>
    have h : (Terms.monomials e 1).Spans (fun x => (e x j:ℝ)) := by
      simpa only [Terms.monomials,Terms.powers,Terms.constant,Terms.product,
        Terms.affineTerms,one_mul] using (Terms.monomials e 1).term_value ((),some j)
    simpa only [pow_succ] using ih.times h

theorem coordinate_poly (e : Coordinates K) (j : Fin dK) {d : ℕ}
    {p : Polynomial ℝ} (hp : p.natDegree ≤ d) :
    (Terms.monomials e d).Spans (fun x => p.eval (e x j:ℝ)) := by
  simp only [eval_range hp]
  refine Terms.Spans.sums _ (f := fun i x => p.coeff i * (e x j:ℝ)^i) ?_
  intro i hi
  exact ((coordinate_power e j i).raise (by have := Finset.mem_range.mp hi; omega)).scalar _

theorem extend_path (hf : Horizontal.Path X f) :
    ∃ g ∈ X.paths, ∃ y, ∀ n : ℕ, f n = g (n • y) := by
  let j : Fin dK := ⟨0,Module.finrank_pos⟩
  choose p hp hp' using hf
  let g := fun t => X.coord.symm (fun i => (p i).eval (e t j:ℝ))
  refine ⟨g,(X.graded g).mpr ?_,e.symm (fun _ => 1),?_⟩
  · intro i
    simpa only [g,Equiv.apply_symm_apply] using coordinate_poly e j (hp i)
  intro n
  apply X.coord.injective
  funext i
  unfold g
  rw [Equiv.apply_symm_apply,hp',map_nsmul,AddEquiv.apply_symm_apply,Pi.smul_apply,nsmul_eq_mul,
    mul_one,Int.cast_natCast]

theorem initial_path (U : Horizontal.Slice A) (hf : Path X f) (hu : ∀ n, f n ∈ U.H) :
    f ∈ (initial U).F.poly.H 0 := by
  obtain ⟨g,hg,y,he⟩ := extend_path hf
  have h₁ (k n : ℕ) : Layers.derive f k n = X.iterate g (List.replicate k y) (n • y) := by
    induction k generalizing n with
    | zero => exact he n
    | succ k ih =>
      simp only [Layers.derive,Layers.delta,Layers.shift,Pi.mul_apply,Pi.inv_apply,ih,
        List.replicate_succ,iterate,PolynomialSpace.diff,add_smul,one_smul]
  have h₂ (k n : ℕ) : Layers.derive f k n ∈ U.H := by
    induction k generalizing n with
    | zero => exact hu n
    | succ k ih => exact U.H.mul_mem (ih _) (U.H.inv_mem (ih _))
  apply Layers.criterion.mpr
  intro k n
  refine ⟨h₂ k n,?_⟩
  rw [h₁,zero_add]
  change _ ∈ A.layer k
  simpa only [List.length_replicate] using A.polynomial hg (List.replicate k y) (n • y)

end SarnakK.PrimeTransfer.MarkWave.OneParameter
