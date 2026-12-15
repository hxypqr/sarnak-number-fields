module

public import SarnakK.Local

/-!
# Positivity of the unrooted cube sum

For a positive order, fix every increment except the first one. The
remaining data are an ordered pair of admissible origins for two parallel
faces, with repetition allowed. Summing over both origins gives a square.
This works on any finite subset of an additive abelian group.
-/

@[expose] public section

namespace SarnakK
open scoped Classical NumberField

variable {G : Type} [AddCommGroup G]

namespace CubeFaces

variable {B : Finset G} {s : ℕ}

def directions (B : Finset G) (s : ℕ) (p : B × (Fin (s + 1) → B))
    (i : Fin (s + 1)) : G :=
  if i = 0 then 0 else (p.2 i : G) - (p.1 : G)

noncomputable def origins (B : Finset G) (s : ℕ) (d : Fin (s + 1) → G) : Finset G :=
  B.filter fun x => ∀ ω : Finset (Fin (s + 1)), 0 ∉ ω → x + ∑ i ∈ ω, d i ∈ B

noncomputable def face (s : ℕ) (f : G → ℝ) (d : Fin (s + 1) → G) (x : G) : ℝ :=
  ∏ ω ∈ (Finset.univ.erase (0 : Fin (s + 1))).powerset, f (x + ∑ i ∈ ω, d i)

private lemma vertices {p : B × (Fin (s + 1) → B)} {d : Fin (s + 1) → G}
    (h : directions B s p = d) (ω : Finset (Fin (s + 1))) (hω : 0 ∉ ω) :
    cubeVertex B (s + 1) p ω = (p.1 : G) + ∑ i ∈ ω, d i ∧
    cubeVertex B (s + 1) p (insert 0 ω) = (p.2 0 : G) + ∑ i ∈ ω, d i := by
  have he : (∑ i ∈ ω, ((p.2 i : G) - (p.1 : G))) = ∑ i ∈ ω, d i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≠ 0 := fun he => hω (he ▸ hi)
    simpa only [directions, ite_eq_right hi'] using congrFun h i
  unfold cubeVertex
  rw [Finset.sum_insert hω, he]
  exact ⟨rfl, by abel⟩

private lemma valid_iff {p : B × (Fin (s + 1) → B)} {d : Fin (s + 1) → G}
    (h : directions B s p = d) :
    p ∈ cubesIn B (s + 1) ↔ ((p.1 : G), (p.2 0 : G)) ∈ origins B s d ×ˢ origins B s d := by
  rw [Finset.mem_product]
  constructor
  · intro hp
    have hv := (Finset.mem_filter.mp hp).2
    constructor
    · refine Finset.mem_filter.mpr ⟨p.1.property, fun ω hω => ?_⟩
      rw [← (vertices h ω hω).1]
      exact hv ω
    · refine Finset.mem_filter.mpr ⟨(p.2 0).property, fun ω hω => ?_⟩
      rw [← (vertices h ω hω).2]
      exact hv (insert 0 ω)
  · rintro ⟨hx, hy⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ω => ?_⟩
    by_cases hω : 0 ∈ ω
    · have he := (vertices h (ω.erase 0) (Finset.notMem_erase _ _)).2
      rw [Finset.insert_erase hω] at he
      rw [he]
      exact (Finset.mem_filter.mp hy).2 _ (Finset.notMem_erase _ _)
    · rw [(vertices h ω hω).1]
      exact (Finset.mem_filter.mp hx).2 _ hω

private lemma factor {p : B × (Fin (s + 1) → B)} {d : Fin (s + 1) → G}
    (h : directions B s p = d) (f : G → ℝ) :
    (∏ ω : Finset (Fin (s + 1)), f (cubeVertex B (s + 1) p ω)) =
      face s f d p.1 * face s f d (p.2 0) := by
  have he := Finset.prod_powerset_insert (Finset.notMem_erase (0 : Fin (s + 1)) Finset.univ)
    (fun ω => f (cubeVertex B (s + 1) p ω))
  rw [Finset.insert_erase (Finset.mem_univ _), Finset.powerset_univ] at he
  rw [he]
  unfold face
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun ω hω => ?_)
    (Finset.prod_congr rfl fun ω hω => ?_)
  · exact congrArg f (vertices h ω (Finset.subset_erase.mp (Finset.mem_powerset.mp hω)).2).1
  · exact congrArg f (vertices h ω (Finset.subset_erase.mp (Finset.mem_powerset.mp hω)).2).2

private lemma one_fiber (f : G → ℝ) (d : Fin (s + 1) → G) (hd : d 0 = 0) :
    (∑ p ∈ cubesIn B (s + 1) with directions B s p = d,
      ∏ ω : Finset (Fin (s + 1)), f (cubeVertex B (s + 1) p ω)) =
      (∑ x ∈ origins B s d, face s f d x) ^ 2 := by
  calc
    _ = ∑ z ∈ origins B s d ×ˢ origins B s d, face s f d z.1 * face s f d z.2 := by
      refine Finset.sum_bij (fun p _ => ((p.1 : G), (p.2 0 : G))) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hp
        exact (valid_iff h₂).mp h₁
      · intro p hp q hq he
        have he₁ : (p.1 : G) = (q.1 : G) := congrArg Prod.fst he
        have he₂ : (p.2 0 : G) = (q.2 0 : G) := congrArg Prod.snd he
        refine Prod.ext (Subtype.ext he₁) (funext fun i => Subtype.ext ?_)
        by_cases hi : i = 0
        · subst i
          exact he₂
        have hx := congrFun ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) i
        simpa only [directions, ite_eq_right hi, he₁, sub_left_inj] using hx
      · rintro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        have hx' := Finset.mem_filter.mp hx
        let z (i : Fin (s + 1)) : G := if i = 0 then y else x + d i
        have hz (i : Fin (s + 1)) : z i ∈ B := by
          by_cases hi : i = 0
          · simpa only [z, ite_eq_left hi] using (Finset.mem_filter.mp hy).1
          · simpa only [z, ite_eq_right hi, Finset.sum_singleton] using
              hx'.2 {i} (by simp [Ne.symm hi])
        let p : B × (Fin (s + 1) → B) := (⟨x, hx'.1⟩, fun i => ⟨z i, hz i⟩)
        have hp : directions B s p = d := by
          funext i
          by_cases hi : i = 0
          · subst i
            simp [directions, hd]
          · simp [directions, p, z, hi]
        have he : ((p.1 : G), (p.2 0 : G)) = (x, y) := by simp [p, z]
        refine ⟨p, Finset.mem_filter.mpr ⟨(valid_iff hp).mpr ?_, hp⟩, he⟩
        rw [he]
        exact hxy
      · intro p hp
        exact factor (Finset.mem_filter.mp hp).2 f
    _ = _ := by rw [Finset.sum_product, sq, Finset.sum_mul_sum]

/-- Ordered pairs of parallel faces parameterize a fiber of cubes. -/
theorem sum_squares (B : Finset G) (s : ℕ) (f : G → ℝ) :
    (∑ p ∈ cubesIn B (s + 1), ∏ ω : Finset (Fin (s + 1)), f (cubeVertex B (s + 1) p ω)) =
      ∑ d ∈ (cubesIn B (s + 1)).image (directions B s), (∑ x ∈ origins B s d, face s f d x) ^ 2 := by
  symm
  refine Finset.sum_image' _ fun p _ => ?_
  exact (one_fiber (B := B) f (directions B s p) (by simp [directions])).symm

end CubeFaces

theorem cube_sum_nonneg (B : Finset G) {s : ℕ} (hs : 0 < s) (f : G → ℝ) :
    0 ≤ ∑ p ∈ cubesIn B s, ∏ ω : Finset (Fin s), f (cubeVertex B s p ω) := by
  cases s with
  | zero => omega
  | succ s =>
    rw [CubeFaces.sum_squares]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem boxUniformity_nonneg (B : Finset G) {s : ℕ} (hs : 0 < s) (f : G → ℝ) :
    0 ≤ boxUniformity B s f :=
  Real.rpow_nonneg (div_nonneg (cube_sum_nonneg B hs f) (by positivity)) _

/-- Taking the integer power recovers the normalized cube sum, also for an empty box. -/
theorem boxUniformity_pow (B : Finset G) {s : ℕ} (hs : 0 < s) (f : G → ℝ) :
    boxUniformity B s f ^ (2 ^ s : ℕ) =
      (∑ p ∈ cubesIn B s, ∏ ω : Finset (Fin s), f (cubeVertex B s p ω)) /
        ((cubesIn B s).card : ℝ) := by
  unfold boxUniformity
  rw [show (2 : ℝ) ^ s = ((2 ^ s : ℕ) : ℝ) by norm_cast]
  exact Real.rpow_inv_natCast_pow (div_nonneg (cube_sum_nonneg B hs f) (by positivity))
    (by positivity)

theorem localAverage_nonneg {K : Type} [Field K] [NumberField K]
    (e : 𝓞 K ≃+ (Fin (Module.finrank ℚ K) → ℤ)) {s : ℕ} (hs : 0 < s)
    (L : ℝ) (h : ℕ) {X : ℝ} (hX : 0 ≤ X) : 0 ≤ localAverage e s L h X :=
  div_nonneg (Finset.sum_nonneg fun _ _ => boxUniformity_nonneg _ hs _) (pow_nonneg hX _)

end SarnakK
