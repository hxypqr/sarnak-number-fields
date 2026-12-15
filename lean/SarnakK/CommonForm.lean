module

public import SarnakK.FormCorrection
public import SarnakK.FormRigidity
public import SarnakK.ForbiddenColours

/-!
# Reconstructing the common positive part

The approximating polynomials have integral coefficients after pullback.
On a common progression the difference is integral, so a bounded
difference forces exact agreement in every positive degree. Bézout then
constructs the common form directly on the original lattice.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Forms
open scoped NumberField BigOperators

variable {R ι : Type} [CommRing R] {d : ℕ} {a b M : R}

theorem common_form {P Q : R → ℝ} (hP : Level d M P) (hQ : Level d M Q)
    {r s : ℕ} (ha : a ∣ (r : R)) (hb : b ∣ (s : R)) (hc : Nat.Coprime r s)
    (he : ∀ x, P (b * x) = Q (a * x)) :
    ∃ W : R → ℝ, Level d M W ∧ (∀ x, W (a * x) = P x) ∧ (∀ x, W (b * x) = Q x) := by
  obtain ⟨c,hc'⟩ := ha
  obtain ⟨e,he'⟩ := hb
  obtain ⟨u,v,hbez⟩ := integer_bezout hc d
  have h₁ := homogeneous_of_integral (level_integral hP)
  have h₂ := homogeneous_of_integral (level_integral hQ)
  refine ⟨_,level_plus (level_scale u (level_substitute c hP))
    (level_scale v (level_substitute e hQ)),?_,?_⟩
  · intro x
    try dsimp only
    rw [mul_left_comm c a, mul_left_comm e a, ← he, ← mul_assoc a c,
      ← mul_assoc b e, ← hc', ← he', h₁ r, h₁ s]
    linear_combination P x * hbez
  · intro x
    try dsimp only
    rw [mul_left_comm c b, mul_left_comm e b, he, ← mul_assoc a c,
      ← mul_assoc b e, ← hc', ← he', h₂ r, h₂ s]
    linear_combination Q x * hbez

variable [Fintype ι]

theorem pullback_agreement (P Q : ℕ → R → ℝ) (a b : R)
    (hP : ∀ i ≤ d, Integral i (P i)) (hQ : ∀ i ≤ d, Integral i (Q i))
    (B : Module.Basis ι ℤ R) (z : R) (k : ℕ) {H : ℝ}
    (hgap : ∀ i : ℕ, 0 < i → i ≤ d → 2 ^ i * H < (k : ℝ) ^ i * (i.factorial : ℝ))
    (h : Samples B z d k H (fun x => evaluate P d (b * x) - evaluate Q d (a * x))) :
    ∀ i : ℕ, 0 < i → i ≤ d → ∀ x, P i (b * x) = Q i (a * x) := by
  let D := fun i x => P i (b * x) - Q i (a * x)
  have hd (i : ℕ) (hi : i ≤ d) : Integral i (D i) := by
    exact level_one.mp (level_sub (level_one.mpr (substitute b (hP i hi)))
      (level_one.mpr (substitute a (hQ i hi))))
  have he : evaluate D d = (fun x => evaluate P d (b * x) - evaluate Q d (a * x)) := by
    funext x
    simp only [evaluate, D, Finset.sum_sub_distrib]
  rw [← he] at h
  intro i hi hi' x
  exact sub_eq_zero.mp (congrFun (positive_parts_zero D d hd B z k hgap h i hi hi') x)

theorem reconstruct (P Q : ℕ → R → ℝ)
    (hP : ∀ i ≤ d, Integral i (P i)) (hQ : ∀ i ≤ d, Integral i (Q i))
    {r s : ℕ} (ha : a ∣ (r : R)) (hb : b ∣ (s : R)) (hc : Nat.Coprime r s)
    (h : ∀ i : ℕ, 0 < i → i ≤ d → ∀ x, P i (b * x) = Q i (a * x)) :
    ∃ W : ℕ → R → ℝ, (∀ i ≤ d, Integral i (W i)) ∧
      ∀ x, evaluate W d (a * x) = evaluate P d x := by
  have hex (i : ℕ) (hi : i ≤ d) :
      ∃ w : R → ℝ, Integral i w ∧ ∀ x, w (a * x) = P i x := by
    by_cases hz : i = 0
    · subst i
      have h0 (x : R) : P 0 0 = P 0 x := by
        simpa using homogeneous_of_integral (hP 0 hi) 0 x
      exact ⟨P 0,hP 0 hi,fun x => (h0 _).symm.trans (h0 x)⟩
    obtain ⟨w,hw,hwa,_⟩ := common_form (level_one.mpr (hP i hi))
      (level_one.mpr (hQ i hi)) ha hb hc (h i (Nat.pos_of_ne_zero hz) hi)
    exact ⟨w,level_one.mp hw,hwa⟩
  choose! W hw he using hex
  refine ⟨W,hw,fun x => Finset.sum_congr rfl fun i hi => ?_⟩
  exact he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem colour_mem {p : 𝓞 K} {A : List (𝓞 K)} (hp : p ∈ A) :
    rationalBelow p ∈ Overlap.labelColours A := by
  induction A with
  | nil => simp at hp
  | cons x A ih =>
    rw [Overlap.labelColours]
    rcases List.mem_cons.mp hp with h | h
    · exact Finset.mem_insert.mpr (.inl (congrArg rationalBelow h))
    · exact Finset.mem_insert.mpr (.inr (ih h))

theorem reconstruct_disjoint (A B : List (𝓞 K))
    (ha : ∀ p ∈ A, Prime (Ideal.span {p})) (hb : ∀ p ∈ B, Prime (Ideal.span {p}))
    (hc : Disjoint (Overlap.labelColours A) (Overlap.labelColours B))
    (P Q : ℕ → 𝓞 K → ℝ) (hP : ∀ i ≤ d, Integral i (P i)) (hQ : ∀ i ≤ d, Integral i (Q i))
    (b : Module.Basis ι ℤ (𝓞 K)) (z : 𝓞 K) (k : ℕ) {H : ℝ}
    (hgap : ∀ i : ℕ, 0 < i → i ≤ d → 2 ^ i * H < (k : ℝ) ^ i * (i.factorial : ℝ))
    (h : Samples b z d k H
      (fun x => evaluate P d (B.prod * x) - evaluate Q d (A.prod * x))) :
    ∃ W : ℕ → 𝓞 K → ℝ, (∀ i ≤ d, Integral i (W i)) ∧
      ∀ x, evaluate W d (A.prod * x) = evaluate P d x := by
  have hne (p) (hp : p ∈ A) (q) (hq : q ∈ B) : rationalBelow p ≠ rationalBelow q := by
    intro he
    exact Finset.disjoint_left.mp hc (colour_mem hp) (he.symm ▸ colour_mem hq)
  exact reconstruct P Q hP hQ (divides_below_product A ha) (divides_below_product B hb)
    (below_product_coprime A B ha hb hne) (pullback_agreement P Q _ _ hP hQ b z k hgap h)

end SarnakK.Forms
