module

public import SarnakK.DetectKPolynomial

/-!
# Coordinate polynomials satisfy the group finite-difference criterion

For every list of increments, the corresponding iterated derivative
lies in the layer indexed by the length of the list.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Malcev.Terms
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M k : ℕ} {g : 𝓞 K → X.G}

def fall (X : PolynomialSpace e) (k : ℕ) (g : 𝓞 K → X.G) :=
  ∀ i, DegreeDrop e (X.degree i) k (fun x => X.coord (g x) i)

def diff (X : PolynomialSpace e) (a : 𝓞 K) (g : 𝓞 K → X.G) (x : 𝓞 K) :=
  g (x+a) * (g x)⁻¹

def iterate (X : PolynomialSpace e) (g : 𝓞 K → X.G) : List (𝓞 K) → 𝓞 K → X.G
  | [] => g
  | a :: l => X.diff a (X.iterate g l)

theorem fall.path (h : X.fall k g) : g ∈ X.paths := by
  rw [X.graded]
  exact fun i => (h i).span.raise (Nat.sub_le _ _)

theorem fall_start (h : g ∈ X.paths) : X.fall 0 g := fun i =>
  ⟨by simpa only [Nat.sub_zero] using (X.graded g).mp h i,fun ht => by omega⟩

theorem fall.diff (h : X.fall k g) (A : X.CentralData s M) (a : 𝓞 K) :
    X.fall (k+1) (X.diff a g) := by
  let u (x : 𝓞 K) := Sum.elim (X.coord (g (x+a))) (X.coord ((g x)⁻¹))
  let v (x : 𝓞 K) := Sum.elim (X.coord (g x)) (X.coord ((g x)⁻¹))
  let w := Sum.elim X.degree X.degree
  have hg := (X.graded _).mp h.path
  have hi := (X.graded _).mp (X.paths.inv_mem h.path)
  have hu : ∀ i, (monomials e (w i)).Spans (fun x => u x i) := by
    rintro (i|i)
    · exact DegreeDrop.translate (hg i) a
    exact hi i
  have hv : ∀ i, (monomials e (w i)).Spans (fun x => v x i) := by
    rintro (i|i)
    · exact hg i
    exact hi i
  have hd : ∀ i, DegreeDrop e (w i) (k+1) (fun x => u x i - v x i) := by
    rintro (i|i)
    · exact (h i).next a
    simp only [u,v,Sum.elim_inr,sub_self]
    exact DegreeDrop.zero _ _ _
  intro i
  obtain ⟨p,_,he⟩ := (A.law.formula i).2
  have hh := DegreeDrop.eval_delta (x := u) (y := v) (w := w) hu hv hd (X.product_degree i he)
  simpa only [u,v,← he,mul_inv_cancel,A.law.zero,Pi.zero_apply,sub_zero,
    PolynomialSpace.diff] using hh

namespace CentralData

variable (A : X.CentralData s M)

include A in
theorem iterate_drop (h : g ∈ X.paths) (l : List (𝓞 K)) :
    X.fall l.length (X.iterate g l) := by
  induction l with
  | nil => exact fall_start h
  | cons a l ih => exact ih.diff A a

def GroupPolynomial (A : X.CentralData s M) (g : 𝓞 K → X.G) :=
  ∀ l : List (𝓞 K), ∀ t, X.iterate g l t ∈ A.layer l.length

theorem polynomial (h : g ∈ X.paths) : A.GroupPolynomial g := by
  intro l t
  exact A.mem_layer.mpr fun i hi => (A.iterate_drop h l i).vanish hi t

include A in
theorem iterate_stop (h : g ∈ X.paths) {l : List (𝓞 K)} (hl : s < l.length) (t : 𝓞 K) :
    X.iterate g l t = 1 := by
  have hi := A.descending hl (A.polynomial h l t)
  rwa [A.layer_stop,Subgroup.mem_bot] at hi

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
