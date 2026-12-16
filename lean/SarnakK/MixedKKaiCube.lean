module

public import SarnakK.BoxEmbedding
public import SarnakK.KaiKSimultaneous
public import SarnakK.ClassCRT

/-!
# A mixed cube estimate for the prime patterns needed here

Fix a vertex. The other functions may differ from edge to edge. Each
other vertex can be removed using a direction that preserves its value
and moves the distinguished vertex freely.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] {m : ℕ}

variable {H : Type} [CommRing H] [Fintype H]

def pushCube (B : Finset (𝓞 K)) (ρ : 𝓞 K →+ H)
    (x : B × (Fin m → B)) : CubeSpace H m :=
  (ρ x.1,fun i => ρ ((x.2 i : 𝓞 K) - x.1))

variable {B : Finset (𝓞 K)} {ρ : 𝓞 K →+ H}

omit [Fintype H] in
theorem pushCube_vertex (x : B × (Fin m → B)) (v : Finset (Fin m)) :
    vertex H v (pushCube B ρ x) = ρ (cubeVertex B m x v) := by
  simp only [pushCube,vertex,cubeVertex,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_sum]

omit [Fintype H] in
theorem pushCube_injective (hB : PreservesDiff B ρ) :
    Function.Injective (pushCube (m:=m) B ρ) := by
  intro x y hxy
  have h (v : Finset (Fin m)) := congrArg (vertex H v) hxy
  simp only [pushCube_vertex] at h
  refine Prod.ext (Subtype.ext (hB.injOn x.1.property y.1.property (by simpa only [cubeVertex_empty] using h ∅))) ?_
  funext i
  apply Subtype.ext
  apply hB.injOn (x.2 i).property (y.2 i).property
  simpa only [cubeVertex,Finset.sum_singleton,add_sub_cancel] using h {i}

omit [Fintype H] in
theorem pushCube_support (hB : PreservesDiff B ρ) (y : CubeSpace H m)
    (h : ∀ v, ∃ z ∈ B, ρ z = vertex H v y) :
    y ∈ (cubesIn B m).image (pushCube B ρ) := by
  choose z hz hρ using h
  let x : B × (Fin m → B) := (⟨z ∅,hz _⟩,fun i => ⟨z {i},hz _⟩)
  have hx (v : Finset (Fin m)) : cubeVertex B m x v = z v := by
    induction v using Finset.induction_on with
    | empty => exact cubeVertex_empty B _ _
    | @insert i v hi ih =>
      have hstep : z (insert i v) - z v = z {i} - z ∅ := by
        refine hB _ (hz _) _ (hz _) _ (hz _) _ (hz _) ?_
        simp only [map_sub,hρ,vertex,LinearMap.coe_mk,AddHom.coe_mk,
          Finset.sum_insert hi,Finset.sum_empty,Finset.sum_singleton]
        abel
      rw [← ih] at hstep
      unfold cubeVertex at hstep ⊢
      rw [Finset.sum_insert hi,add_comm ((x.2 i:𝓞 K)-x.1),← add_assoc,← hstep]
      abel
  refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun v => by
    rw [hx]; exact hz v⟩,?_⟩
  apply Prod.ext
  · change ρ (z ∅) = y.1
    simp [hρ,vertex]
  funext i
  change ρ (z {i}-z ∅) = y.2 i
  simp [hρ,vertex]

theorem mixed_extension (hB : PreservesDiff B ρ) (F : Finset (Fin m) → 𝓞 K → ℂ) :
    (∑ y : CubeSpace H m, ∏ v, extendZero B ρ (F v) (vertex H v y)) =
      ∑ x ∈ cubesIn B m, ∏ v, F v (cubeVertex B m x v) := by
  let S := (cubesIn B m).image (pushCube B ρ)
  let g (y : CubeSpace H m) := ∏ v, extendZero B ρ (F v) (vertex H v y)
  have h (y) (hy : y ∉ S) : g y = 0 := by
    by_contra hn
    apply hy
    refine pushCube_support hB y (fun v => extendZero_support (f:=F v) ?_)
    intro hz
    exact hn (Finset.prod_eq_zero (Finset.mem_univ v) hz)
  rw [← Finset.sum_subset (f:=g) (Finset.subset_univ S) (fun y _ hy => h _ hy)]
  unfold S
  rw [Finset.sum_image (pushCube_injective hB).injOn]
  refine Finset.sum_congr rfl fun x hx => Finset.prod_congr rfl fun v _ => ?_
  rw [pushCube_vertex]
  exact extendZero_apply hB _ ((Finset.mem_filter.mp hx).2 v)

theorem finite_corner_bound (v : Finset (Fin m)) (hm : 0 < m)
    (f : H → ℂ) (g : Finset (Fin m) → H → ℂ) (hg : ∀ w x, ‖g w x‖ ≤ 1) :
    ‖𝔼 x : CubeSpace H m, f (vertex H v x) *
      ∏ w ∈ Finset.univ.erase v, g w (vertex H w x)‖ ^ (2 ^ ((2:ℕ)^m-1)) ≤
        gowersPower ((2:ℕ)^m-1-1) f := by
  let S := Finset.univ.erase v
  have hs : S.card = (2:ℕ)^m-1 := by simp [S, Fintype.card_finset]
  have hp : 1 < (2:ℕ)^m := one_lt_pow₀ (by decide) hm.ne'
  have hn := Finset.card_pos.mp (show 0 < S.card by omega)
  rw [← hs]
  refine generalized_von_neumann S hn (vertex H v).toAddMonoidHom
    (fun w => (vertex H w).toAddMonoidHom) ?_ f g (fun w _ => hg w)
  intro w hw
  obtain ⟨a,ha,ha'⟩ := vertex_pair H (Finset.ne_of_mem_erase hw).symm 1 0
  refine ⟨(LinearMap.toSpanSingleton H (CubeSpace H m) a).toAddMonoidHom,?_,?_⟩
  · intro z
    change vertex H v (z • a) = z
    rw [map_smul,ha,smul_eq_mul,mul_one]
  intro z
  change vertex H w (z • a) = 0
  rw [map_smul,ha',smul_zero]

end SarnakK.PrimeClasses.Kai
