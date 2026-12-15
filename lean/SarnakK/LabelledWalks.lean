module

public import SarnakK.PrunedPaths

/-!
# Labelled walks with the vertex and edge masses of the lifting argument

The entry c x y counts the labels available for one directed step. Each
choice is counted independently along a walk. Thus steps can repeat, and
several labels over one pair of centres contribute their full multiplicity.
The normalization is unchanged when edges or vertices are deleted.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type}

def walkKernel (L N : ℝ) (c : V → V → ℕ) (x y : V) : ℝ :=
  L / N ^ 2 * (c x y : ℝ)

variable [Fintype V]

/-- Walks from x of prescribed length terminating anywhere in B. -/
def walks (c : V → V → ℕ) (B : Finset V) : ℕ → V → ℕ
  | 0, x => if x ∈ B then 1 else 0
  | n + 1, x => ∑ y, c x y * walks c B n y

def walkCount (c : V → V → ℕ) (A B : Finset V) (n : ℕ) : ℕ :=
  ∑ x ∈ A, walks c B n x

theorem iterate_walks {L N : ℝ} (hL : 0 < L) (hN : 0 < N)
    (c : V → V → ℕ) (B : Finset V) (n : ℕ) (x : V) :
    (step (1 / L) (walkKernel L N c))^[n] (ind B) x =
      (walks c B n x : ℝ) / N ^ (2 * n) := by
  induction n generalizing x with
  | zero => by_cases hx : x ∈ B <;> simp [walks, ind, hx]
  | succ n ih =>
    rw [Function.iterate_succ_apply', step, walks, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ih, walkKernel, Nat.cast_mul, Nat.mul_succ, pow_add]
    field_simp <;> ring

/-- A length-n labelled walk has mass 1 / (L N^(2n)). -/
theorem iterate_walkCount {L N : ℝ} (hL : 0 < L) (hN : 0 < N)
    (c : V → V → ℕ) (A B : Finset V) (n : ℕ) :
    (1 / L) * (∑ x ∈ A, (step (1 / L) (walkKernel L N c))^[n] (ind B) x) =
      (walkCount c A B n : ℝ) / (L * N ^ (2 * n)) := by
  simp only [iterate_walks hL hN c B n, walkCount, Nat.cast_sum, ← Finset.sum_div]
  field_simp <;> ring

theorem four_walk_count {L N b : ℝ} (hL : 0 < L) (hN : 0 < N)
    (c : V → V → ℕ) (A B : Finset V)
    (h : b ≤ (1 / L) * ∑ x ∈ A, step (1 / L) (walkKernel L N c)
      (step (1 / L) (walkKernel L N c) (two (1 / L) (walkKernel L N c) B)) x) :
    b * (L * N ^ 8) ≤ (walkCount c A B 4 : ℝ) := by
  apply (le_div_iff₀ (by positivity : 0 < L * N ^ 8)).mp
  exact h.trans_eq (iterate_walkCount hL hN c A B 4)

omit [Fintype V] in
private theorem exists_start (A : Finset V) (f : V → ℕ) :
    0 < ∑ x ∈ A, f x ↔ ∃ x ∈ A, 0 < f x := by
  constructor
  · intro h
    by_contra hn
    apply h.ne'
    refine Finset.sum_eq_zero fun x hx => ?_
    by_contra hne
    exact hn ⟨x, hx, Nat.pos_of_ne_zero hne⟩
  · rintro ⟨x, hx, h⟩
    exact h.trans_le (Finset.single_le_sum (fun y _ => Nat.zero_le (f y)) hx)

theorem walks_pos_iff (c : V → V → ℕ) (B : Finset V) (n : ℕ) (x : V) :
    0 < walks c B n x ↔ ∃ p : ℕ → V, p 0 = x ∧ p n ∈ B ∧
      ∀ i < n, 0 < c (p i) (p (i + 1)) := by
  induction n generalizing x with
  | zero =>
    rw [walks]
    constructor
    · intro h
      have hx : x ∈ B := by
        by_contra hx
        simp [hx] at h
      exact ⟨fun _ => x, rfl, hx, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    · rintro ⟨p, hp, hB, _⟩
      rw [hp] at hB
      simp [hB]
  | succ n ih =>
    rw [walks, exists_start]
    constructor
    · rintro ⟨y, _, h⟩
      have hxy : 0 < c x y := by
        apply Nat.pos_of_ne_zero
        intro he
        simp [he] at h
      have hy : 0 < walks c B n y := by
        apply Nat.pos_of_ne_zero
        intro he
        simp [he] at h
      obtain ⟨q, hq, hB, hs⟩ := (ih y).mp hy
      let p : ℕ → V
        | 0 => x
        | i + 1 => q i
      refine ⟨p, rfl, hB, ?_⟩
      intro i hi
      cases i with
      | zero =>
        change 0 < c x (q 0)
        rwa [hq]
      | succ i => exact hs i (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨p, hp, hB, hs⟩
      have hxy := hs 0 (Nat.zero_lt_succ n)
      rw [hp] at hxy
      refine ⟨p 1, Finset.mem_univ _, Nat.mul_pos hxy ((ih (p 1)).mpr ?_)⟩
      exact ⟨fun i => p (i + 1), rfl, hB, fun i hi => hs (i + 1) (Nat.succ_lt_succ hi)⟩

theorem walkCount_pos_iff (c : V → V → ℕ) (A B : Finset V) (n : ℕ) :
    0 < walkCount c A B n ↔ ∃ p : ℕ → V, p 0 ∈ A ∧ p n ∈ B ∧
      ∀ i < n, 0 < c (p i) (p (i + 1)) := by
  rw [walkCount, exists_start]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨p, hp, hB, hs⟩ := (walks_pos_iff c B n x).mp h
    exact ⟨p, hp.symm ▸ hx, hB, hs⟩
  · rintro ⟨p, hp, hB, hs⟩
    exact ⟨p 0, hp, (walks_pos_iff c B n (p 0)).mpr ⟨p, rfl, hB, hs⟩⟩

/-- Choose actual labelled edges. Using Fin n avoids any dummy label when n = 0. -/
theorem walkCount_edges {E : Type} (src dst : E → V) (c : V → V → ℕ)
    (hl : ∀ x y, 0 < c x y → ∃ e, src e = x ∧ dst e = y)
    (A B : Finset V) (n : ℕ) (h : 0 < walkCount c A B n) :
    ∃ (p : ℕ → V) (f : Fin n → E), p 0 ∈ A ∧ p n ∈ B ∧
      ∀ i : Fin n, src (f i) = p i.val ∧ dst (f i) = p (i.val + 1) := by
  obtain ⟨p, hp, hB, hs⟩ := (walkCount_pos_iff c A B n).mp h
  have he (i : Fin n) := hl _ _ (hs i.val i.isLt)
  choose f hf using he
  exact ⟨p, f, hp, hB, hf⟩

theorem four_walk_exists {L N b : ℝ} (hL : 0 < L) (hN : 0 < N) (hb : 0 < b)
    (c : V → V → ℕ) (A B : Finset V)
    (h : b ≤ (1 / L) * ∑ x ∈ A, step (1 / L) (walkKernel L N c)
      (step (1 / L) (walkKernel L N c) (two (1 / L) (walkKernel L N c) B)) x) :
    ∃ p : ℕ → V, p 0 ∈ A ∧ p 4 ∈ B ∧ ∀ i < 4, 0 < c (p i) (p (i + 1)) := by
  apply (walkCount_pos_iff c A B 4).mp
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (four_walk_count hL hN c A B h))

def reached (c : V → V → ℕ) (A : Finset V) (n : ℕ) (y : V) : Prop :=
  ∃ p : ℕ → V, p 0 ∈ A ∧ p n = y ∧ ∀ i < n, 0 < c (p i) (p (i + 1))

/-- In a simultaneous lift, the starting regular points can miss less than σ
of the target set after four strong steps. The quantifier on B is uniform. -/
theorem four_walk_coverage {L N b σ : ℝ} (hL : 0 < L) (hN : 0 < N) (hb : 0 < b)
    (c : V → V → ℕ) (A U : Finset V)
    (h : ∀ B ⊆ U, σ ≤ mass (1 / L) B →
      b ≤ (1 / L) * ∑ x ∈ A, step (1 / L) (walkKernel L N c)
        (step (1 / L) (walkKernel L N c) (two (1 / L) (walkKernel L N c) B)) x) :
    mass (1 / L) (U.filter fun y => ¬ reached c A 4 y) < σ := by
  by_contra! hbad
  obtain ⟨p, hp, hB, hs⟩ := four_walk_exists hL hN hb c A _
    (h _ (Finset.filter_subset _ _) hbad)
  exact (Finset.mem_filter.mp hB).2 ⟨p, hp, rfl, hs⟩

end SarnakK.RobustSet
