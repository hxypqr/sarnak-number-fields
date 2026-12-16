module

public import SarnakK.MarkWaveRealization

/-!
# Products of spaces with polynomial trajectory subgroups

The coordinate index is any finite type. This permits sums and
dependent sums while retaining the original degree bounds. A single
reindexing recovers the finite ordinal convention for transport.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}

structure PolynomialSpace (e : Coordinates K) where
  G : Type
  [group : Group G]
  I : Type
  [finite : Fintype I]
  coord : G ≃ (I → ℝ)
  degree : I → ℕ
  lattice : Subgroup G
  paths : Subgroup (𝓞 K → G)
  graded : ∀ f, f ∈ paths ↔ ∀ i, (Terms.monomials e (degree i)).Spans (fun v => coord (f v) i)

attribute [instance] PolynomialSpace.group PolynomialSpace.finite

namespace PolynomialSpace

variable (X : PolynomialSpace e) {p : Presentation}

def realization (e : Coordinates K) (M : Realization p) : PolynomialSpace e where
  G := M.G
  I := Fin p.dim
  coord := M.law.coord
  degree := M.profile
  lattice := M.lattice
  paths := M.paths e
  graded _ := M.law.mem_paths

def trivial (e : Coordinates K) : PolynomialSpace e where
  G := Unit
  I := Fin 0
  coord := {
    toFun := fun _ => 0
    invFun := fun _ => ()
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }
  degree := fun _ => 0
  lattice := ⊤
  paths := ⊤
  graded _ := ⟨fun _ i => Fin.elim0 i,fun _ => Subgroup.mem_top _⟩

theorem hasGrades : Bundle.HasGrades e X.paths := by
  let a := Fintype.equivFin X.I
  let c : X.G ≃ Space (Fintype.card X.I) := X.coord.trans (Equiv.arrowCongr a (Equiv.refl ℝ))
  refine ⟨_,X.degree ∘ a.symm,c,?_⟩
  intro f
  rw [X.graded]
  constructor
  · exact fun hf j => hf (a.symm j)
  intro hf j
  simpa only [c,Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,
    Equiv.refl_apply,Equiv.symm_apply_apply] using hf (a j)

theorem constant (g : X.G) : (fun _ => g) ∈ X.paths := by
  rw [X.graded]
  exact fun i => Terms.monomial_constant e _ (X.coord g i)

theorem affine {f : 𝓞 K → X.G} (hf : f ∈ X.paths) (a b : 𝓞 K) :
    (fun t => f (site a b t)) ∈ X.paths := by
  obtain ⟨_,_,_,h⟩ := X.hasGrades
  exact h.affine hf a b

def product (Y : PolynomialSpace e) : PolynomialSpace e where
  G := X.G × Y.G
  I := X.I ⊕ Y.I
  coord := (Equiv.prodCongr X.coord Y.coord).trans
    (Equiv.sumArrowEquivProdArrow X.I Y.I ℝ).symm
  degree := Sum.elim X.degree Y.degree
  lattice := X.lattice.prod Y.lattice
  paths := {
    carrier := {f | (Prod.fst ∘ f) ∈ X.paths ∧ (Prod.snd ∘ f) ∈ Y.paths}
    one_mem' := ⟨X.paths.one_mem,Y.paths.one_mem⟩
    mul_mem' := fun hf hg =>
      ⟨X.paths.mul_mem hf.1 hg.1,Y.paths.mul_mem hf.2 hg.2⟩
    inv_mem' := fun hf => ⟨X.paths.inv_mem hf.1,Y.paths.inv_mem hf.2⟩ }
  graded f := by
    constructor
    · rintro ⟨hx,hy⟩ (i|j)
      · exact (X.graded _).mp hx i
      exact (Y.graded _).mp hy j
    intro h
    exact ⟨(X.graded (Prod.fst ∘ f)).mpr (fun i => h (.inl i)),(Y.graded (Prod.snd ∘ f)).mpr (fun i => h (.inr i))⟩

def tuple {J : Type} [Fintype J] (Z : J → PolynomialSpace e) : PolynomialSpace e where
  G := ∀ j, (Z j).G
  I := Σ j, (Z j).I
  coord := {
    toFun := fun x i => (Z i.1).coord (x i.1) i.2
    invFun := fun y j => (Z j).coord.symm (fun i => y ⟨j,i⟩)
    left_inv := fun x => funext fun i => (Z i).coord.symm_apply_apply (x i)
    right_inv := by
      intro y
      funext i
      simp }
  degree i := (Z i.1).degree i.2
  lattice := Subgroup.pi Set.univ (fun j => (Z j).lattice)
  paths := {
    carrier := {f | ∀ j, (fun v => f v j) ∈ (Z j).paths}
    one_mem' := fun j => (Z j).paths.one_mem
    mul_mem' := fun hf hg j => (Z j).paths.mul_mem (hf j) (hg j)
    inv_mem' := fun hf j => (Z j).paths.inv_mem (hf j) }
  graded f := ⟨fun hf j => ((Z j.1).graded _).mp (hf j.1) j.2,
    fun h j => ((Z j).graded (fun v => f v j)).mpr (fun i => h ⟨j,i⟩)⟩

end PolynomialSpace
end SarnakK.PrimeTransfer.MarkWave
