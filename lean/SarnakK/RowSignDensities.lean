module

public import SarnakK.RowSignLinear

/-!
# Verifying the local probability factors on the integral lattice
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "dK" => Module.finrank ℚ K

private theorem density_ratio (R : Type) [CommRing R] [Fintype R] :
    1 - density R = (Nat.card Rˣ:ℝ) / (Fintype.card R:ℝ) := by
  let e : Rˣ ≃ {x : R // IsUnit x} := {
    toFun := fun x => ⟨x,x.isUnit⟩
    invFun := fun x => x.property.unit
    left_inv := fun x => Units.ext (by simp)
    right_inv := fun x => Subtype.ext (by simp) }
  have h (x : R) : 1 - bad x = if IsUnit x then (1:ℝ) else 0 := by
    by_cases hx : IsUnit x <;> simp [bad,hx]
  have hs : ∑ x : R, (1 - bad x) = (Nat.card Rˣ:ℝ) := by
    simp only [h,Finset.sum_boole,Nat.card_congr e,Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [← hs,← Fintype.expect_eq_sum_div_card,Finset.expect_sub_distrib,Fintype.expect_const]
  rfl

private theorem local_product {R J : Type} [CommRing R] [Fintype R]
    (s : Finset J) (f : J → R) :
    (∏ j ∈ s, (1 - bad (f j)) / (1 - density R)) =
      ((Fintype.card R:ℝ) / (Nat.card Rˣ:ℝ)) ^ s.card *
      (if ∀ j ∈ s, IsUnit (f j) then (1:ℝ) else 0) := by
  split
  · rename_i h
    rw [mul_one,← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [bad,h j hj,density_ratio,one_div]
  rename_i h
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  rw [mul_zero]
  exact Finset.prod_eq_zero hj (by simp [bad,hj'])

def cubeReduction (K : Type) [Field K] [NumberField K] (p : ℕ) (x : CubeSpace (𝓞 K) m) :
    CubeSpace (ModRing K p) m :=
  (reduceMod K p x.1,fun i => reduceMod K p (x.2 i))

theorem cubeReduction_onto (K : Type) [Field K] [NumberField K] (p m : ℕ) :
    Function.Surjective (cubeReduction K (m := m) p) := by
  intro y
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective y.1
  choose z hz using fun i => Ideal.Quotient.mk_surjective (y.2 i)
  exact ⟨(x,z),Prod.ext hx (funext hz)⟩

theorem cubeReduction_fibres (K : Type) [Field K] [NumberField K] (p : ℕ)
    (x y : CubeSpace (𝓞 K) m) :
    cubeReduction K p x = cubeReduction K p y ↔
      ∃ z : CubeSpace (𝓞 K) m, x = y + (p:𝓞 K) • z := by
  have h (a b : 𝓞 K) : reduceMod K p a = reduceMod K p b ↔
      ∃ t : 𝓞 K, a = b + (p:𝓞 K)*t := by
    rw [reduceMod,Ideal.Quotient.eq,Ideal.mem_span_singleton]
    exact exists_congr fun _ => sub_eq_iff_eq_add'
  constructor
  · intro he
    obtain ⟨u,hu⟩ := (h _ _).mp (congrArg Prod.fst he)
    choose z hz using fun i => (h _ _).mp (congrFun (congrArg Prod.snd he) i)
    exact ⟨(u,z),Prod.ext hu (funext hz)⟩
  rintro ⟨z,rfl⟩
  exact Prod.ext ((h _ _).mpr ⟨z.1,rfl⟩) (funext fun i => (h _ _).mpr ⟨z.2 i,rfl⟩)

theorem reduced_vertex (p : ℕ) [Fintype (ModRing K p)] (v : Finset (Fin m))
    (b z : CubeSpace (𝓞 K) m) (q : ℕ) :
    form v (cubeReduction K p b + (q:ModRing K p) • cubeReduction K p z) =
      reduceMod K p (vertex (𝓞 K) v b +
        ((q:𝓞 K) • vertex (𝓞 K) v) z) := by
  have he : cubeReduction K p (b + (q:𝓞 K) • z) =
      cubeReduction K p b + (q:ModRing K p) • cubeReduction K p z := by
    ext <;> simp [cubeReduction,smul_eq_mul]
  rw [← he]
  have hh := vertex_reduce K p v (b + (q:𝓞 K) • z)
  rw [map_add,map_smul] at hh
  exact hh.symm

theorem cube_densities (w : ℕ) (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m) :
    FormDensities S (fun v => vertex (𝓞 K) v b)
      (fun v => (classModulus w : 𝓞 K) • vertex (𝓞 K) v) (latticeFactor K w S b) := by
  refine ⟨fun p hp => by simp [latticeFactor,hp],?_⟩
  intro p hp
  let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
  let f (v : Finset (Fin m)) (x : CubeSpace (ModRing K p) m) :=
    form v (cubeReduction K p b + (classModulus w:ModRing K p) • x)
  refine ⟨_,inferInstance,cubeReduction K p,cubeReduction_onto K p m,
    cubeReduction_fibres K p,f,fun v _ z => reduced_vertex p v b z _,?_⟩
  rw [latticeFactor,dite_eq_left hp,classBeta,Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  have h := local_product S (fun v => f v x)
  rw [card_modRing,Nat.cast_pow] at h
  by_cases hu : ∀ j ∈ S, IsUnit (f j x)
  · rw [ite_eq_left hu] at h ⊢
    exact h
  rw [ite_eq_right hu] at h ⊢
  exact h

def chooseBlock {E : Type} (j : Bool) (x : E × E) : E := if j then x.1 else x.2

def pairForm {E : Type} [AddCommGroup E] [Module (𝓞 K) E] (L : E →ₗ[𝓞 K] 𝓞 K)
    (j : Bool) : E × E →ₗ[𝓞 K] 𝓞 K :=
  if j then L.comp (LinearMap.fst (𝓞 K) E E) else L.comp (LinearMap.snd (𝓞 K) E E)

theorem pair_densities (w : ℕ) (v : Finset (Fin m)) (b : CubeSpace (𝓞 K) m) :
    FormDensities Finset.univ (fun _ : Bool => vertex (𝓞 K) v b)
      (fun j => (classModulus w : 𝓞 K) • pairForm (K := K) (vertex (𝓞 K) v) j)
      (pairFactor K w v b) := by
  refine ⟨fun p hp => by simp [pairFactor,hp],?_⟩
  intro p hp
  let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
  let r := cubeReduction K (m := m) p
  let Z := CubeSpace (ModRing K p) m
  let f (j : Bool) (x : Z × Z) :=
    form v (r b + (classModulus w:ModRing K p) • chooseBlock j x)
  refine ⟨Z × Z,inferInstance,Prod.map r r,?_,?_,f,?_,?_⟩
  · rintro ⟨x,y⟩
    obtain ⟨a,ha⟩ := cubeReduction_onto K p m x
    obtain ⟨c,hc⟩ := cubeReduction_onto K p m y
    exact ⟨(a,c),Prod.ext ha hc⟩
  · intro x y
    constructor
    · intro h
      obtain ⟨u,hu⟩ := (cubeReduction_fibres K p x.1 y.1).mp (congrArg Prod.fst h)
      obtain ⟨z,hz⟩ := (cubeReduction_fibres K p x.2 y.2).mp (congrArg Prod.snd h)
      exact ⟨(u,z),Prod.ext hu hz⟩
    rintro ⟨z,rfl⟩
    exact Prod.ext ((cubeReduction_fibres K p _ _).mpr ⟨z.1,rfl⟩)
      ((cubeReduction_fibres K p _ _).mpr ⟨z.2,rfl⟩)
  · intro j _ x
    cases j
    · exact reduced_vertex p v b x.2 _
    exact reduced_vertex p v b x.1 _
  rw [pairFactor,dite_eq_left hp,Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  have h := local_product Finset.univ (fun j => f j x)
  rw [card_modRing,Nat.cast_pow,Fintype.prod_bool] at h
  by_cases hu : ∀ j ∈ (Finset.univ : Finset Bool), IsUnit (f j x)
  · rw [ite_eq_left hu] at h ⊢
    exact h
  rw [ite_eq_right hu] at h ⊢
  exact h

end SarnakK.PrimeClasses
