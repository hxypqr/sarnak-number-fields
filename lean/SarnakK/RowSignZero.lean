module

public import SarnakK.RowSignComplex

/-!
# Lifting complex zero-extended functions on a box
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {B : Finset G} {ρ : G →+ H} {s : ℕ}

def complexLift (B : Finset G) (ρ : G →+ H) (s : ℕ)
    (p : B × (Fin s → B)) : H × (Fin s → H) :=
  (ρ p.1, fun i => ρ ((p.2 i : G) - (p.1 : G)))

theorem complexLift_injective (hB : PreservesDiff B ρ) (s : ℕ) :
    Function.Injective (complexLift B ρ s) := by
  intro p q hpq
  have he : ρ p.1 = ρ q.1 := congrArg Prod.fst hpq
  refine Prod.ext (Subtype.ext (hB.injOn p.1.property q.1.property he)) ?_
  funext i
  refine Subtype.ext (hB.injOn (p.2 i).property (q.2 i).property ?_)
  have hd : ρ ((p.2 i : G) - p.1) = ρ ((q.2 i : G) - q.1) :=
    congrFun (congrArg Prod.snd hpq) i
  rwa [map_sub, map_sub, he, sub_left_inj] at hd

/-- Recover a lattice cube from the lifts of its vertices. Differences
measured along parallel edges are forced to agree in the lattice. -/
theorem complexLift_mem (hB : PreservesDiff B ρ) (y : H × (Fin s → H))
    (hv : ∀ ω : Finset (Fin s), ∃ x ∈ B, ρ x = y.1 + ∑ i ∈ ω, y.2 i) :
    y ∈ (cubesIn B s).image (complexLift B ρ s) := by
  choose v hvB hvρ using hv
  let p : B × (Fin s → B) := (⟨v ∅, hvB ∅⟩, fun i => ⟨v {i}, hvB {i}⟩)
  have he (ω : Finset (Fin s)) : cubeVertex B s p ω = v ω := by
    induction ω using Finset.induction_on with
    | empty => rw [cubeVertex_empty]
    | @insert i ω hi ih =>
      have hd : v (insert i ω) - v ω = v {i} - v ∅ := by
        refine hB _ (hvB _) _ (hvB _) _ (hvB _) _ (hvB _) ?_
        simp only [map_sub, hvρ, Finset.sum_insert hi, Finset.sum_empty, Finset.sum_singleton]
        abel
      have ht : cubeVertex B s p (insert i ω) = cubeVertex B s p ω + (v {i} - v ∅) := by
        unfold cubeVertex
        rw [Finset.sum_insert hi]
        dsimp only [p]
        abel
      rw [ht, ih, ← hd]
      abel
  refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · intro ω
    rw [he]
    exact hvB _
  · apply Prod.ext
    · change ρ (v ∅) = y.1
      simp [hvρ]
    · funext i
      change ρ (v {i} - v ∅) = y.2 i
      simp [hvρ]

variable [Fintype H]

theorem complexVertexSum_extendZero (hB : PreservesDiff B ρ) (s : ℕ) (f : G → ℂ) :
    complexVertexSum s (extendZero B ρ f) = complexCubeSum B s f := by
  let F := extendZero B ρ f
  unfold complexVertexSum complexCubeSum
  apply congrArg Complex.re
  calc
    _ = ∑ y ∈ (cubesIn B s).image (complexLift B ρ s),
        ∏ ω : Finset (Fin s), vertexConj ω.card (F (y.1 + ∑ i ∈ ω, y.2 i)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      by_contra hn
      refine hy (complexLift_mem hB y (fun ω => extendZero_support (f := f) ?_))
      intro hz
      exact hn (Finset.prod_eq_zero (Finset.mem_univ ω) (by
        rw [show F _ = 0 from hz,vertexConj_zero]))
    _ = _ := by
      rw [Finset.sum_image (complexLift_injective hB s).injOn]
      refine Finset.sum_congr rfl fun p hp => Finset.prod_congr rfl fun ω _ => ?_
      have he : (complexLift B ρ s p).1 + (∑ i ∈ ω, (complexLift B ρ s p).2 i) =
          ρ (cubeVertex B s p ω) := by
        simp only [complexLift,cubeVertex,map_add,map_sum]
      rw [he]
      exact congrArg (vertexConj _)
        (extendZero_apply hB f ((Finset.mem_filter.mp hp).2 ω))

theorem complexPower_extendZero (hB : PreservesDiff B ρ) (n : ℕ) (f : G → ℂ) :
    gowersPower n (extendZero B ρ f) =
      complexCubeSum B (n+1) f / (Fintype.card H : ℝ) ^ (n+2) := by
  rw [gowersPower_complex,complexVertexSum_extendZero hB]

theorem complexCubeSum_nonneg (hB : PreservesDiff B ρ) (n : ℕ) (f : G → ℂ) :
    0 ≤ complexCubeSum B (n+1) f := by
  have h := gowersPower_nonneg n (extendZero B ρ f)
  rwa [complexPower_extendZero hB,le_div_iff₀ (by positivity),zero_mul] at h

theorem complexBoxUniformity_pow (hB : PreservesDiff B ρ) (n : ℕ) (f : G → ℂ) :
    complexBoxUniformity B (n+1) f ^ (2^(n+1) : ℕ) =
      complexCubeSum B (n+1) f / ((cubesIn B (n+1)).card : ℝ) := by
  unfold complexBoxUniformity
  rw [show (2 : ℝ) ^ (n+1) = ((2 ^ (n+1) : ℕ) : ℝ) by norm_cast]
  exact Real.rpow_inv_natCast_pow (div_nonneg (complexCubeSum_nonneg hB n f)
    (by positivity)) (by positivity)

theorem complexPower_extendZero_le (hB : PreservesDiff B ρ) (n : ℕ) (f : G → ℂ) :
    gowersPower n (extendZero B ρ f) ≤ complexBoxUniformity B (n+1) f ^ (2^(n+1) : ℕ) := by
  rw [complexPower_extendZero hB,complexBoxUniformity_pow hB]
  by_cases he : cubesIn B (n+1) = ∅
  · simp [complexCubeSum,he]
  have hp : 0 < (cubesIn B (n+1)).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  refine div_le_div_of_nonneg_left (complexCubeSum_nonneg hB n f) (by positivity) ?_
  have hcard : (cubesIn B (n+1)).card ≤ Fintype.card H ^ (n+2) := by
    have h := Finset.card_le_univ ((cubesIn B (n+1)).image (complexLift B ρ (n+1)))
    rw [Finset.card_image_of_injective _ (complexLift_injective hB _),
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_succ'] at h
    exact h
  exact_mod_cast hcard

end SarnakK
