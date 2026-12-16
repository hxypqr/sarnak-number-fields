module

public import SarnakK.DetectKFrame

/-!
# The adapted frame of an integral polynomial group
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Hecke Lifting Interpolation Central
open scoped Classical BigOperators commutatorElement Manifold ContDiff


variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M P : ℕ} (A : X.CentralData s M) (hg : X.ExactGrid)

def frame : Frame X.G X.I where
  Γ := X.lattice
  layer := A.layer
  axis := A.axisGroup
  coord := X.coord
  columns := A.firstEquiv
  first := A.firstKind
  second := A.chart hg
  weight := X.degree
  order := X.arrangement
  j := A.j

theorem frame_line (i : X.I) (t : ℝ) : (A.frame hg).line i t = A.ray i t :=
  A.firstKind.injective ((A.firstKind.apply_symm_apply _).trans (A.first_ray i t).symm)

theorem frame_axis (t : ℝ) : (A.frame hg).line A.j t = A.Z.z t :=
  (A.frame_line hg _ _).trans (A.ray_axis t)

theorem frame_exp (v : X.I → ℝ) (t : ℝ) :
    A.firstKind.symm (t • v) = A.flow (A.firstKind.symm v) t := by
  apply A.firstKind.injective
  rw [A.first_flow,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem frame_product (v : X.I → ℝ) (n : ℕ) (hn : n ≤ Fintype.card X.I) :
    A.partialProduct v n = (A.frame hg).word v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [A.product_step v hn,Frame.word,dite_eq_left (show n < Fintype.card X.I from hn),A.frame_line,ih (by omega)]
    rfl

theorem frame_tangent (h : MalcevBasis A hg P) : (A.frame hg).TangentBound P := by
  intro i j
  choose c h₁ h₂ he using h.height i j
  refine ⟨c,fun k => ⟨h₁ k,h₂ k⟩,?_⟩
  intro k
  have hv : A.structureConstant i j = fun l => (c l:ℝ) := funext he
  simp only [A.frame_line,← hv]
  exact A.structure_derivative _ _ _

theorem frame_rational (h : MalcevBasis A hg P) :
    letI := X.euclidean; letI := X.globalChart
    (A.frame hg).Rational s P := by
  let _ := X.euclidean
  let _ := X.globalChart
  refine ⟨A.law.zero,X.coordinate_smooth,?_,?_,?_,A.frame_tangent hg h,
    fun v => A.frame_product hg v _ le_rfl,A.chart_grid hg,A.discrete_lattice hg,
    A.compact_quotient hg,h.order,fun i => ⟨A.positive i,A.bound i⟩,A.adapted,
    A.layers_closed_connected,⟨A.layer_zero,A.layer_one⟩,A.layer_stop,A.descending,
    A.bracket,A.lower_central_stop,?_,A.axis_central,?_,h.line⟩
  · change ContMDiff _ _ _ X.coord.symm
    apply ContMDiff.of_comp_isOpenEmbedding X.euclidean_open
    rw [Equiv.self_comp_symm]
    exact contMDiff_id
  · intro v t u
    change A.firstKind.symm _ = A.firstKind.symm _ * A.firstKind.symm _
    rw [A.frame_exp,A.frame_exp,A.frame_exp,A.flow_add]
  · intro v k
    change HasDerivAt (fun t : ℝ => X.coord (A.firstKind.symm (t • v)) k) (X.columns s v k) 0
    have hh := A.flow_tangent (A.firstKind.symm v) k
    rw [← A.columns_first,Equiv.apply_symm_apply] at hh
    simp only [A.frame_exp]
    exact hh
  · change Set.range A.Z.z = Set.range ((A.frame hg).line A.j)
    rw [funext (A.frame_axis hg)]
  intro t
  change (A.frame hg).line A.j t ∈ X.lattice ↔ _
  rw [A.frame_axis hg,A.orbit_period hg]

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
