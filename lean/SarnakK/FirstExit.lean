module

public import SarnakK.PrunedPaths

/-!
# First exit from expanding vertex sets

The induced graph may lose a large mass of edges away from the starting
set. Charge only paths that first leave the prescribed neighbourhood at
each layer. The size of each loss comes from the incoming degree test.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type} [Fintype V]

/-- Apply the small-root estimate at every stage of a pruning process
whose individual mass increments are bounded by d. -/
theorem prune_uniform {t C ε e d b : ℝ} (ht : 0 < t) (hc : 0 ≤ C) (he : 0 ≤ e)
    (hε : 8 * C * ε ≤ t) (hb : 8 * C * b ≤ t) (hgap : 4 * e + t * d ≤ t * b)
    (r : ℕ → ℝ) (h0 : r 0 = 0) (hr : ∀ n, 0 ≤ r n)
    (hstep : ∀ n, r (n + 1) ≤ r n + d)
    (hcost : ∀ n, t / 2 * r n ≤ e + C * (r n) ^ 2 + C * ε * r n)
    (n : ℕ) : t * r n ≤ 4 * e := by
  refine prune_barrier ht he hgap r h0 hstep ?_ n
  intro k hk
  exact prune_small_root (hr k)
    ((mul_le_mul_of_nonneg_left hk (show 0 ≤ 8 * C by positivity)).trans hb) hε (hcost k)

theorem inside_flux {m : ℝ} (hm : 0 ≤ m) (T : V → V → ℝ)
    (ht : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, (m * ∑ y, T x y) ≤ 1) (A B : Finset V)
    (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (m * ∑ x ∈ A, m * ∑ y ∈ B, T x y * f y) ≤ m * ∑ y ∈ B, f y := by
  have hc (y : V) : (m * ∑ x ∈ A, T x y) ≤ 1 := by
    refine le_trans ?_ (hr y)
    apply mul_le_mul_of_nonneg_left _ hm
    have he : (∑ x ∈ A, T x y) = ∑ x ∈ A, T y x :=
      Finset.sum_congr rfl fun x _ => hs x y
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun x _ _ => ht y x)
  have he : (∑ x ∈ A, m * ∑ y ∈ B, T x y * f y) =
      ∑ y ∈ B, (m * ∑ x ∈ A, T x y) * f y := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [he]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
    mul_le_of_le_one_left (hf y) (hc y)) hm

theorem exit_layer {m t : ℝ} (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1)
    (ht : 0 ≤ t) (T T' : V → V → ℝ) (hs : ∀ x y, T x y = T y x)
    (hp : ∀ x y, 0 ≤ T' x y) (hle : ∀ x y, T' x y ≤ T x y)
    (hr : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (A B : Finset V) (hin : ∀ y ∉ B, (m * ∑ x ∈ A, T x y) ≤ t)
    (heq : ∀ x ∈ A, ∀ y ∈ B, T' x y = T x y)
    (f g : V → ℝ) (hg : ∀ y, 0 ≤ g y) (hgf : ∀ y, g y ≤ f y) (hf : ∀ y, f y ≤ 1) :
    (m * ∑ x ∈ A, (step m T f x - step m T' g x)) ≤
      (m * ∑ y ∈ B, (f y - g y)) + t := by
  have hT (x y : V) := (hp x y).trans (hle x y)
  have h (x : V) (hx : x ∈ A) : step m T f x - step m T' g x ≤
      (m * ∑ y ∈ B, T x y * (f y - g y)) + (m * ∑ y ∈ Bᶜ, T x y) := by
    let F (y : V) := T x y * f y - T' x y * g y
    have hsplit : step m T f x - step m T' g x = m * ∑ y, F y := by
      simp only [step, F, Finset.sum_sub_distrib, mul_sub]
    rw [hsplit, ← Finset.sum_add_sum_compl B F, mul_add]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hm
      exact Finset.sum_le_sum fun y hy => by simp [F, heq x hx y hy, mul_sub]
    · apply mul_le_mul_of_nonneg_left _ hm
      refine Finset.sum_le_sum fun y _ => ?_
      unfold F
      exact (sub_le_self _ (mul_nonneg (hp x y) (hg y))).trans
        (mul_le_of_le_one_right (hT x y) (hf y))
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) hm).trans ?_
  rw [Finset.sum_add_distrib, mul_add]
  exact add_le_add (inside_flux hm T hT hs hr A B (fun y => f y - g y)
    (fun y => sub_nonneg.mpr (hgf y))) (escape_flux hm ht hcap T A B hin)

/-- Loss along n steps starting in the first layer is at most n t. -/
theorem first_exit {m t : ℝ} (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1)
    (ht : 0 ≤ t) (T T' : V → V → ℝ) (hs : ∀ x y, T x y = T y x)
    (hp : ∀ x y, 0 ≤ T' x y) (hle : ∀ x y, T' x y ≤ T x y)
    (hr : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (f : V → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (A : ℕ → Finset V)
    (hin : ∀ i < n, ∀ y ∉ A (i + 1), (m * ∑ x ∈ A i, T x y) ≤ t)
    (heq : ∀ i < n, ∀ x ∈ A i, ∀ y ∈ A (i + 1), T' x y = T x y) :
    (m * ∑ x ∈ A 0, ((step m T)^[n] f x - (step m T')^[n] f x)) ≤ (n : ℝ) * t := by
  have hT (x y : V) := (hp x y).trans (hle x y)
  have hr' (x : V) : (m * ∑ y, T' x y) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hle x y) hm).trans (hr x)
  have hpair (k : ℕ) : ∀ x, 0 ≤ (step m T')^[k] f x ∧
      (step m T')^[k] f x ≤ (step m T)^[k] f x ∧ (step m T)^[k] f x ≤ 1 := by
    induction k with
    | zero => exact fun x => ⟨(hf x).1, le_rfl, (hf x).2⟩
    | succ k ih =>
      have hg (x : V) : (step m T')^[k] f x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(ih x).1, (ih x).2.1.trans (ih x).2.2⟩
      have hh (x : V) : (step m T)^[k] f x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(ih x).1.trans (ih x).2.1, (ih x).2.2⟩
      intro x
      simp only [Function.iterate_succ_apply']
      exact ⟨(step_interval hm T' hp hr' _ hg x).1,
        step_mono_pair hm T T' hp hle _ _ (fun y => (ih y).1) (fun y => (ih y).2.1) x,
        (step_interval hm T hT hr _ hh x).2⟩
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i => A (i + 1)) (fun i hi => hin (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => heq (i + 1) (Nat.succ_lt_succ hi))
    simp only [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul]
    exact (exit_layer hm hcap ht T T' hs hp hle hr (A 0) (A 1)
      (hin 0 (Nat.succ_pos _)) (heq 0 (Nat.succ_pos _))
      ((step m T)^[n] f) ((step m T')^[n] f)
      (fun x => (hpair n x).1) (fun x => (hpair n x).2.1)
      (fun x => (hpair n x).2.2)).trans (add_le_add h le_rfl)

/-- At four steps, the incoming degree threshold can be taken to be
β / 16 to preserve three quarters of a lower bound β. -/
theorem four_after_exit {m t β : ℝ} (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1)
    (ht : 0 ≤ t) (hβ : 16 * t ≤ β) (T T' : V → V → ℝ) (hs : ∀ x y, T x y = T y x)
    (hp : ∀ x y, 0 ≤ T' x y) (hle : ∀ x y, T' x y ≤ T x y)
    (hr : ∀ x, (m * ∑ y, T x y) ≤ 1) (A : ℕ → Finset V)
    (hin : ∀ i < 4, ∀ y ∉ A (i + 1), (m * ∑ x ∈ A i, T x y) ≤ t)
    (heq : ∀ i < 4, ∀ x ∈ A i, ∀ y ∈ A (i + 1), T' x y = T x y)
    (S' : Finset V)
    (hfull : β ≤ m * ∑ x ∈ A 0, step m T (step m T (two m T S')) x) :
    3 / 4 * β ≤ m * ∑ x ∈ A 0, step m T' (step m T' (two m T' S')) x := by
  have hf (x : V) : ind S' x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold ind
    split <;> simp
  have hh := first_exit hm hcap ht T T' hs hp hle hr (ind S') hf 4 A hin heq
  rw [Finset.sum_sub_distrib, mul_sub] at hh
  have hl :
      (m * ∑ x ∈ A 0, step m T (step m T (two m T S')) x) -
      (m * ∑ x ∈ A 0, step m T' (step m T' (two m T' S')) x) ≤ 4 * t := by
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  linarith only [hl, hβ, hfull]

end SarnakK.RobustSet

