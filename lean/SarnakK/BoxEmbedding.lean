module

public import SarnakK.BoxPositive
public import SarnakK.Embedding
public import SarnakK.CubeExpansion

/-!
# The Gowers power of a zero-extended word

Every supported cube in the finite group lifts uniquely. Start at the
origin and propagate along each edge, using preservation of differences
on the box. The lifted sum has the same numerator as the box average.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped Classical BigOperators

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {B : Finset G} {ρ : G →+ H} {s : ℕ}

private def ambientCube (B : Finset G) (ρ : G →+ H) (s : ℕ)
    (p : B × (Fin s → B)) : H × (Fin s → H) :=
  (ρ p.1, fun i => ρ ((p.2 i : G) - (p.1 : G)))

private theorem ambientCube_injective (hB : PreservesDiff B ρ) (s : ℕ) :
    Function.Injective (ambientCube B ρ s) := by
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
private theorem ambientCube_mem (hB : PreservesDiff B ρ) (y : H × (Fin s → H))
    (hv : ∀ ω : Finset (Fin s), ∃ x ∈ B, ρ x = y.1 + ∑ i ∈ ω, y.2 i) :
    y ∈ (cubesIn B s).image (ambientCube B ρ s) := by
  choose v hvB hvρ using hv
  let p : B × (Fin s → B) := (⟨v ∅, hvB ∅⟩, fun i => ⟨v {i}, hvB {i}⟩)
  have he (ω : Finset (Fin s)) : cubeVertex B s p ω = v ω := by
    induction ω using Finset.induction_on with
    | empty => rw [cubeVertex_empty]; rfl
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

theorem extendZero_cube_sum (hB : PreservesDiff B ρ) (s : ℕ) (f : G → ℝ) :
    (∑ y : H × (Fin s → H), ∏ ω : Finset (Fin s),
      (extendZero B ρ (fun x => (f x : ℂ)) (y.1 + ∑ i ∈ ω, y.2 i)).re) =
    ∑ p ∈ cubesIn B s, ∏ ω : Finset (Fin s), f (cubeVertex B s p ω) := by
  let F := extendZero B ρ (fun x => (f x : ℂ))
  calc
    _ = ∑ y ∈ (cubesIn B s).image (ambientCube B ρ s),
        ∏ ω : Finset (Fin s), (F (y.1 + ∑ i ∈ ω, y.2 i)).re := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => ?_)
      by_contra hn
      refine hy (ambientCube_mem hB y (fun ω => extendZero_support (f := fun x => (f x : ℂ)) ?_))
      intro hz
      exact hn (Finset.prod_eq_zero (Finset.mem_univ ω) (by rw [show F _ = 0 from hz]; rfl))
    _ = _ := by
      rw [Finset.sum_image (ambientCube_injective hB s).injOn]
      refine Finset.sum_congr rfl (fun p hp => Finset.prod_congr rfl (fun ω _ => ?_))
      have he : (ambientCube B ρ s p).1 + (∑ i ∈ ω, (ambientCube B ρ s p).2 i) =
          ρ (cubeVertex B s p ω) := by
        simp only [ambientCube, cubeVertex, map_add, map_sum]
      rw [he]
      exact congrArg Complex.re (extendZero_apply hB (fun x => (f x : ℂ))
        ((Finset.mem_filter.mp hp).2 ω))

theorem gowersPower_extendZero_eq (hB : PreservesDiff B ρ) (n : ℕ) (f : G → ℝ) :
    gowersPower n (extendZero B ρ (fun x => (f x : ℂ))) =
      (∑ p ∈ cubesIn B (n+1), ∏ ω : Finset (Fin (n+1)), f (cubeVertex B (n+1) p ω)) /
        (Fintype.card H : ℝ) ^ (n+2) := by
  let F := extendZero B ρ (fun x => (f x : ℂ))
  have he : F = fun t => ((F t).re : ℂ) := by
    funext t
    by_cases h : ∃ x ∈ B, ρ x = t <;> simp [F, extendZero, h]
  calc
    _ = gowersPower n (fun t => ((F t).re : ℂ)) := congrArg (gowersPower n) he
    _ = _ := by
      rw [gowersPower_real n (fun t => (F t).re)]
      exact congrArg (fun x : ℝ => x / (Fintype.card H : ℝ) ^ (n+2))
        (extendZero_cube_sum hB (n+1) f)

theorem gowersPower_extendZero_le_boxUniformity (hB : PreservesDiff B ρ) (n : ℕ) (f : G → ℝ) :
    gowersPower n (extendZero B ρ (fun x => (f x : ℂ))) ≤
      boxUniformity B (n+1) f ^ (2 ^ (n+1) : ℕ) := by
  rw [gowersPower_extendZero_eq hB, boxUniformity_pow B (Nat.succ_pos _) f]
  by_cases he : cubesIn B (n+1) = ∅
  · simp [he]
  have hp : 0 < (cubesIn B (n+1)).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  refine div_le_div_of_nonneg_left (cube_sum_nonneg B (Nat.succ_pos _) f) (by positivity) ?_
  have hcard : (cubesIn B (n+1)).card ≤ Fintype.card H ^ (n+2) := by
    have h := Finset.card_le_univ ((cubesIn B (n+1)).image (ambientCube B ρ (n+1)))
    rw [Finset.card_image_of_injective _ (ambientCube_injective hB _),
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_succ'] at h
    exact h
  exact_mod_cast hcard

end SarnakK
