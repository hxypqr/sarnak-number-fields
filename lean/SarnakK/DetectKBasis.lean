module

public import SarnakK.DetectKWalk

/-!
# Quantitative rational Mal'cev basis for an integral polynomial group

These are the basis and filtration conditions of Definitions 3.3
and 3.5 of Leng, Sah and Sawhney (arXiv:2402.17994v3), expressed in
a global chart with the tangent space at the identity identified
with its coordinate space.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting
open scoped Classical BigOperators commutatorElement

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M P r : ℕ}

structure MalcevBasis {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)
    (hg : X.ExactGrid) (P : ℕ) : Prop where
  positive : 1 ≤ s
  filtered : FilteredGroup A
  order : ∀ i j, X.arrangement i ≤ X.arrangement j → X.degree i ≤ X.degree j
  layers : ∀ d, Set.range (fun x : ↥(A.layer d) => A.firstKind x.val) =
    (Submodule.span ℝ (X.tailVectors d) : Set (X.I → ℝ))
  integral : ∀ v, A.chart hg v ∈ X.lattice ↔ ∀ i, ∃ n : ℤ, v i = n
  first : ∀ x t, A.firstKind (A.flow x t) = t • A.firstKind x
  generators : ∀ i t, A.firstKind (A.ray i t) = Pi.single i t
  velocity : ∀ i k, HasDerivAt (fun t => X.coord (A.ray i t) k)
    (X.lieCoord s (X.generator i) k) 0
  derivative : ∀ i j k,
    HasDerivAt (fun t => deriv (fun u => X.coord ⁅A.ray i t,A.ray j u⁆ k) 0)
      (X.columns s (A.structureConstant i j) k) 0
  height : ∀ i j k, ∃ q : ℚ, q.num.natAbs ≤ P ∧ q.den ≤ P ∧ A.structureConstant i j k = q
  nesting : ∀ i j, starts X.degree (X.degree i + X.degree j) (A.structureConstant i j)
  marked : ∀ t, A.firstKind (A.Z.z t) = Pi.single A.j t
  line : PlaneHeight P (Set.range fun x : ↥A.axisGroup => A.firstKind x.val)

theorem CentralData.basis (A : X.CentralData s M) (hg : X.ExactGrid)
    (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M) (hp : M^bracketPrice s r ≤ P) :
    MalcevBasis A hg P := by
  have hP : 1 ≤ P := (pow_pos (show 0 < M by omega) _).trans_le hp
  refine ⟨(A.positive A.j).trans_le (A.bound _),A.filtered hg,fun _ _ => order_degree,
    A.layer_span,A.chart_grid hg,A.first_flow,A.first_ray,fun _ _ => A.flow_tangent _ _,
    A.structure_derivative,?_,A.nesting,A.first_axis,A.line_height hP⟩
  intro i j k
  obtain ⟨q,hn,hd,he⟩ := A.structure_rat hg hr hm i j k
  exact ⟨q,hn.trans hp,hd.trans hp,he⟩

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
