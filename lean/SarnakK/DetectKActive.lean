module

public import SarnakK.DetectKAdditive

/-! # Polynomial paths and the highest-weight active coordinate -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L B P r : ℕ} (A : X.CentralData s M)
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

variable (hc : ∀ x y : X.G, Commute x y)

include hc


variable {g : 𝓞 K → X.G}

theorem first_recover (n : ℕ) {k : ℕ} (hg : A.FromLayer k g)
    (i : X.I) (hi : X.degree i = k+n) :
    (Terms.monomials e n).Spans (fun t => A.firstKind (g t) i) := by
  induction n generalizing k g with
  | zero =>
    apply recover_constant
    intro a x
    have h := (A.adapted _ _).mp ((hg.diff a).value x) i (by omega)
    rwa [PolynomialSpace.diff,A.first_sub hc,Pi.sub_apply] at h
  | succ n ih =>
    apply recover_spans
    intro j
    have h := ih (hg.diff (timeBasis e j)) (by omega)
    simpa only [PolynomialSpace.diff,A.first_sub hc,Pi.sub_apply] using h

theorem first_path (hg : A.GroupPolynomial g) (i : X.I) :
    (Terms.monomials e (X.degree i)).Spans (fun t => A.firstKind (g t) i) := by
  have h : A.FromLayer 0 g := by
    intro l x
    rw [zero_add]
    exact hg _ _
  exact A.first_recover hc _ h i (zero_add _).symm

theorem path_first (h : ∀ i, (Terms.monomials e (X.degree i)).Spans
    (fun t => A.firstKind (g t) i)) : A.GroupPolynomial g := by
  have hh (i : X.I) (l : List (𝓞 K)) : DegreeDrop e (X.degree i) l.length
      (fun t => A.firstKind (X.iterate g l t) i) := by
    induction l with
    | nil => exact ⟨h i,fun h' => (Nat.not_lt_zero _ h').elim⟩
    | cons a l ih =>
      simp only [List.length_cons,iterate,PolynomialSpace.diff,A.first_sub hc,Pi.sub_apply]
      exact ih.next a
  intro l x
  exact (A.adapted _ _).mpr fun i hi => (hh i l).vanish hi x

theorem ray_path (i : X.I) {u : 𝓞 K → ℝ}
    (hu : (Terms.monomials e (X.degree i)).Spans u) :
    A.GroupPolynomial (fun t => A.ray i (u t)) := by
  apply A.path_first hc
  intro j
  by_cases he : j = i
  · subst j
    simp only [A.first_ray,Pi.single_eq_same]
    exact hu
  simp only [A.first_ray,Pi.single_eq_of_ne he]
  exact Terms.monomial_constant _ _ _

theorem active {k : X.I → ℤ} (hg : A.GroupPolynomial g) (hk : k A.j ≠ 0) :
    ∃ i, k i ≠ 0 ∧ (Terms.monomials e (X.degree i)).Spans
      (fun t => form k (A.firstKind (g t))) := by
  let S := Finset.univ.filter fun j => k j ≠ 0
  have hs : S.Nonempty := ⟨A.j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image S X.degree hs
  refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
  apply Terms.Spans.sums (f := fun j t => (k j:ℝ)*A.firstKind (g t) j)
  intro j _
  by_cases hj : k j = 0
  · simp only [hj,Int.cast_zero,zero_mul]
    exact Terms.monomial_constant _ _ _
  exact ((A.first_path hc hg j).raise (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))).scalar _

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
