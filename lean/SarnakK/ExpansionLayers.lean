module

public import SarnakK.FirstExit

/-!
# Expanding the two pruned vertex classes

Start with the union of the two classes. At each stage adjoin every
vertex whose incoming degree from the previous stage reaches the
threshold. Restrict the original kernel to the final stage with its
original measure. The same final restriction works for every pair of
large subsets of the starting class.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type}

def onSet (T : V → V → ℝ) (A : Finset V) (x y : V) : ℝ :=
  if x ∈ A ∧ y ∈ A then T x y else 0

theorem onSet_eq (T : V → V → ℝ) {A : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    onSet T A x y = T x y := by
  simp [onSet, hx, hy]

theorem onSet_nonneg (T : V → V → ℝ) (hp : ∀ x y, 0 ≤ T x y) (A : Finset V) :
    ∀ x y, 0 ≤ onSet T A x y := by
  intro x y
  unfold onSet
  split
  · exact hp x y
  · exact le_rfl

theorem onSet_le (T : V → V → ℝ) (hp : ∀ x y, 0 ≤ T x y) (A : Finset V) :
    ∀ x y, onSet T A x y ≤ T x y := by
  intro x y
  unfold onSet
  split
  · exact le_rfl
  · exact hp x y

theorem onSet_symmetric (T : V → V → ℝ) (hs : ∀ x y, T x y = T y x) (A : Finset V) :
    ∀ x y, onSet T A x y = onSet T A y x := by
  intro x y
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [onSet, hx, hy, hs x y]

theorem onSet_degree (T : V → V → ℝ) {A B : Finset V} {x : V}
    (hx : x ∈ A) (hB : B ⊆ A) :
    (∑ y ∈ B, onSet T A x y) = ∑ y ∈ B, T x y :=
  Finset.sum_congr rfl fun _ hy => onSet_eq T hx (hB hy)

variable [Fintype V]

theorem onSet_rows {m : ℝ} (hm : 0 ≤ m) (T : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ T x y) (hr : ∀ x, (m * ∑ y, T x y) ≤ 1) (A : Finset V) :
    ∀ x, (m * ∑ y, onSet T A x y) ≤ 1 :=
  fun x => (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y _ => onSet_le T hp A x y) hm).trans (hr x)

def layers (m t : ℝ) (T : V → V → ℝ) (A : Finset V) : ℕ → Finset V
  | 0 => A
  | i + 1 => layers m t T A i ∪
      Finset.univ.filter fun y => t ≤ m * ∑ x ∈ layers m t T A i, T x y

theorem mem_layers_succ {m t : ℝ} {T : V → V → ℝ} {A : Finset V} {i : ℕ} {y : V} :
    y ∈ layers m t T A (i + 1) ↔
      y ∈ layers m t T A i ∨ t ≤ m * ∑ x ∈ layers m t T A i, T x y := by
  simp only [layers, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

theorem layers_mono (m t : ℝ) (T : V → V → ℝ) (A : Finset V) {i j : ℕ} (h : i ≤ j) :
    layers m t T A i ⊆ layers m t T A j := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ hx => hx
  | succ j _ ih => exact fun _ hx => mem_layers_succ.mpr (.inl (ih hx))

theorem layers_start (m t : ℝ) (T : V → V → ℝ) (A : Finset V) (n : ℕ) :
    A ⊆ layers m t T A n := by
  simpa only [layers] using layers_mono m t T A (Nat.zero_le n)

theorem layers_seed_mono {m t : ℝ} (hm : 0 ≤ m) (T : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ T x y) {S A : Finset V} (hSA : S ⊆ A) (n : ℕ) :
    layers m t T S n ⊆ layers m t T A n := by
  induction n with
  | zero => exact hSA
  | succ n ih =>
    intro y hy
    apply mem_layers_succ.mpr
    rcases mem_layers_succ.mp hy with h | h
    · exact .inl (ih h)
    · exact .inr (h.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg ih fun x _ _ => hp x y) hm))

/-- A vertex failing the enlargement test has small incoming degree.
Equality at the threshold always puts it in the new layer. -/
theorem layers_outside (m t : ℝ) (T : V → V → ℝ) (A : Finset V) (i : ℕ) :
    ∀ y ∉ layers m t T A (i + 1), (m * ∑ x ∈ layers m t T A i, T x y) < t :=
  fun _ hy => lt_of_not_ge fun h => hy (mem_layers_succ.mpr (.inr h))

/-- Every vertex of a new layer, including the old vertices, has
enough outgoing edges into the preceding layer. -/
theorem layers_previous {m t : ℝ} (hm : 0 ≤ m) (T : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x) (A : Finset V)
    (hA : ∀ x ∈ A, t ≤ m * ∑ y ∈ A, T x y) (n : ℕ) :
    ∀ x ∈ layers m t T A (n + 1), t ≤ m * ∑ y ∈ layers m t T A n, T x y := by
  have hmin (i : ℕ) : ∀ x ∈ layers m t T A i, t ≤ m * ∑ y ∈ layers m t T A i, T x y := by
    induction i with
    | zero => exact hA
    | succ i ih =>
      intro x hx
      have h : t ≤ m * ∑ y ∈ layers m t T A i, T x y := by
        rcases mem_layers_succ.mp hx with h | h
        · exact ih x h
        · exact h.trans_eq (congrArg (m * ·) (Finset.sum_congr rfl fun y _ => hs y x))
      exact h.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (layers_mono m t T A (Nat.le_succ i))
          fun y _ _ => hp x y) hm)
  intro x hx
  rcases mem_layers_succ.mp hx with h | h
  · exact hmin n x h
  · exact h.trans_eq (congrArg (m * ·) (Finset.sum_congr rfl fun y _ => hs y x))

theorem layers_bipartite {m t t₀ : ℝ} (hm : 0 ≤ m) (ht : t ≤ t₀) (T : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x) (U W : Finset V)
    (hU : ∀ x ∈ U, t₀ ≤ m * ∑ y ∈ W, T x y) (hW : ∀ x ∈ W, t₀ ≤ m * ∑ y ∈ U, T x y)
    (n : ℕ) : ∀ x ∈ layers m t T (U ∪ W) n, t ≤ m * ∑ y ∈ layers m t T (U ∪ W) n,
      onSet T (layers m t T (U ∪ W) n) x y := by
  have hUW : U ⊆ U ∪ W := fun _ hy => Finset.mem_union.mpr (.inl hy)
  have hWU : W ⊆ U ∪ W := fun _ hy => Finset.mem_union.mpr (.inr hy)
  have hA : ∀ x ∈ (U ∪ W), t ≤ m * ∑ y ∈ (U ∪ W), T x y := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (ht.trans (hU x h)).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hWU fun y _ _ => hp x y) hm)
    · exact (ht.trans (hW x h)).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hUW fun y _ _ => hp x y) hm)
  intro x hx
  rw [onSet_degree T hx (show layers m t T (U ∪ W) n ⊆ layers m t T (U ∪ W) n from
    fun _ hy => hy)]
  exact layers_previous hm T hp hs (U ∪ W) hA n x (mem_layers_succ.mpr (.inl hx))

/-- The final kernel depends only on the seed A. To control paths
starting in a subset S use the smaller layers grown from S, which
remain inside the same final layer. -/
theorem four_on_layers {m t β : ℝ} (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1)
    (ht : 0 ≤ t) (hβ : 16 * t ≤ β) (T : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, (m * ∑ y, T x y) ≤ 1) (A S S' : Finset V) (hSA : S ⊆ A)
    (hfull : β ≤ m * ∑ x ∈ S, step m T (step m T (two m T S')) x) :
    3 / 4 * β ≤ m * ∑ x ∈ S, step m (onSet T (layers m t T A 4))
      (step m (onSet T (layers m t T A 4)) (two m (onSet T (layers m t T A 4)) S')) x := by
  have hsub (i : ℕ) (hi : i ≤ 4) : layers m t T S i ⊆ layers m t T A 4 :=
    (layers_seed_mono (t := t) hm T hp hSA i).trans (layers_mono m t T A hi)
  refine four_after_exit hm hcap ht hβ T (onSet T (layers m t T A 4)) hs (onSet_nonneg T hp _)
    (onSet_le T hp _) hr (layers m t T S) ?_ ?_ S' hfull
  · exact fun i _ y hy => (layers_outside m t T S i y hy).le
  · exact fun i hi _ hx _ hy => onSet_eq T (hsub i hi.le hx) (hsub (i+1) hi hy)

end SarnakK.RobustSet
