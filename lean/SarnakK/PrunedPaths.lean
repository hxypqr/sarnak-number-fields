module

public import SarnakK.RobustPaths

/-!
# Controlling paths after pruning

A one-step loss e gives loss at most n e in an n-step pairing.
All bounds are with respect to the original vertex measure, even after
deleting vertices. The comparison kernel need not be symmetric.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type} [Fintype V]

theorem subset_energy (m : ℝ) (T : V → V → ℝ) (A : Finset V) :
    (m * ∑ x, ind A x * step m T (ind A) x) =
      m * ∑ x ∈ A, m * ∑ y ∈ A, T x y := by
  simp [step, ind, ite_mul, mul_ite]

theorem step_interval {m : ℝ} (hm : 0 ≤ m) (T : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ T x y) (hr : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (f : V → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (x : V) :
    step m T f x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact mul_nonneg hm (Finset.sum_nonneg fun y _ => mul_nonneg (hp x y) (hf y).1)
  · refine le_trans ?_ (hr x)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
      mul_le_of_le_one_right (hp x y) (hf y).2) hm

theorem step_l1 {m : ℝ} (hm : 0 ≤ m) (T : V → V → ℝ)
    (hs : ∀ x y, T x y = T y x) (hr : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (m * ∑ x, step m T f x) ≤ m * ∑ x, f x := by
  have h := adjoint m hs (fun _ => 1) f
  simp only [one_mul] at h
  rw [h]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hm
  exact mul_le_of_le_one_left (hf x) (by simpa [step] using hr x)

theorem step_loss {m : ℝ} (T T' : V → V → ℝ)
    (hle : ∀ x y, T' x y ≤ T x y) (f g : V → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    (m * ∑ x, f x * step m T g x) - (m * ∑ x, f x * step m T' g x) ≤
      m * ∑ x, m * ∑ y, (T x y - T' x y) := by
  simp only [step, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h : f x * g y ≤ 1 :=
    (mul_le_of_le_one_right (hf x).1 (hg y).2).trans (hf x).2
  have hx := mul_le_of_le_one_right (sub_nonneg.mpr (hle x y)) h
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg m)]

theorem escape_flux {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hcap : m * Fintype.card V ≤ 1) (T : V → V → ℝ) (A B : Finset V)
    (hin : ∀ y ∉ B, (m * ∑ x ∈ A, T x y) ≤ t) :
    (m * ∑ x ∈ A, m * ∑ y ∈ Bᶜ, T x y) ≤ t := by
  have h : m * ((Bᶜ : Finset V).card : ℝ) ≤ 1 := by
    refine le_trans ?_ hcap
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ Bᶜ) hm
  calc
    _ = m * ∑ y ∈ Bᶜ, m * ∑ x ∈ A, T x y := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ m * ∑ _y ∈ Bᶜ, t := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun y hy => hin y (Finset.mem_compl.mp hy)) hm
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_of_le_one_left ht h

theorem incident_loss {m : ℝ} (hm : 0 ≤ m) (T : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, (m * ∑ y, T x y) ≤ 1) (R : Finset V) :
    (m * ∑ x, m * ∑ y, if x ∈ R ∨ y ∈ R then T x y else 0) ≤ 2 * mass m R := by
  let L (x y : V) := if x ∈ R then T x y else 0
  have hL : (m * ∑ x, m * ∑ y, L x y) ≤ mass m R := by
    have h (x : V) : (m * ∑ y, L x y) ≤ ind R x := by
      by_cases hx : x ∈ R
      · simpa [L, hx, ind] using hr x
      · simp [L, hx, ind]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) hm).trans_eq ?_
    simp [ind, mass]
  have hR : (m * ∑ x, m * ∑ y, L y x) ≤ mass m R := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa only [Finset.mul_sum] using hL
  refine le_trans ?_ ((add_le_add hL hR).trans_eq (two_mul _).symm)
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hm
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hm
  by_cases hx : x ∈ R <;> by_cases hy : y ∈ R <;> simp [L, hx, hy, hs y x, hp x y]

theorem prune_small_root {r t C ε e : ℝ} (hr : 0 ≤ r)
    (hs : 8 * C * r ≤ t) (he : 8 * C * ε ≤ t)
    (h : t / 2 * r ≤ e + C * r ^ 2 + C * ε * r) : t * r ≤ 4 * e := by
  linarith only [h, mul_le_mul_of_nonneg_right hs hr, mul_le_mul_of_nonneg_right he hr]

theorem prune_barrier {t e b d : ℝ} (ht : 0 < t) (he : 0 ≤ e)
    (hb : 4 * e + t * d ≤ t * b) (r : ℕ → ℝ) (h0 : r 0 = 0)
    (hstep : ∀ n, r (n + 1) ≤ r n + d)
    (hgate : ∀ n, r n ≤ b → t * r n ≤ 4 * e) (n : ℕ) : t * r n ≤ 4 * e := by
  induction n with
  | zero => rw [h0, mul_zero]; exact mul_nonneg (by norm_num) he
  | succ n ih =>
    apply hgate
    refine (hstep n).trans ?_
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add]
    exact (add_le_add ih le_rfl).trans hb

theorem step_mono_pair {m : ℝ} (hm : 0 ≤ m) (T T' : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ T' x y) (hle : ∀ x y, T' x y ≤ T x y)
    (f g : V → ℝ) (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) (x : V) :
    step m T' f x ≤ step m T g x := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hm
  exact mul_le_mul (hle x y) (hfg y) (hf y) ((hp x y).trans (hle x y))

theorem path_telescoping (m : ℝ) (T T' : V → V → ℝ)
    (hs : ∀ x y, T x y = T y x) (f g g' : V → ℝ) :
    (m * ∑ x, f x * step m T g x) - (m * ∑ x, f x * step m T' g' x) =
      ((m * ∑ x, step m T f x * g x) - (m * ∑ x, step m T f x * g' x)) +
      ((m * ∑ x, f x * step m T g' x) - (m * ∑ x, f x * step m T' g' x)) := by
  rw [adjoint m hs f g, adjoint m hs f g']
  ring

omit [Fintype V] in
theorem path_iter_loss (P : (V → ℝ) → Prop) (A B : (V → ℝ) → (V → ℝ))
    (Q : (V → ℝ) → (V → ℝ) → ℝ) (e : ℝ)
    (ha : ∀ f, P f → P (A f)) (hb : ∀ f, P f → P (B f))
    (had : ∀ f g, Q f (A g) = Q (A f) g)
    (hl : ∀ f g, P f → P g → Q f (A g) - Q f (B g) ≤ e)
    (n : ℕ) (f g : V → ℝ) (hf : P f) (hg : P g) :
    Q f (A^[n] g) - Q f (B^[n] g) ≤ (n : ℝ) * e := by
  have stable (k : ℕ) : P (B^[k] g) := by
    induction k with
    | zero => exact hg
    | succ k ih => rw [Function.iterate_succ_apply']; exact hb _ ih
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ, had]
    have h := hl f _ hf (stable n)
    rw [had] at h
    linarith only [ih (A f) (ha f hf), h]

/-- Four-step paths lost by removing an arbitrary subkernel. The error
is at most four times the removed *edge mass*, with no renormalization. -/
theorem four_step_loss {m : ℝ} (hm : 0 ≤ m) (T T' : V → V → ℝ)
    (hs : ∀ x y, T x y = T y x) (hp : ∀ x y, 0 ≤ T' x y)
    (hle : ∀ x y, T' x y ≤ T x y) (hr : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (S S' : Finset V) :
    (m * ∑ x ∈ S, step m T (step m T (two m T S')) x) -
      (m * ∑ x ∈ S, step m T' (step m T' (two m T' S')) x) ≤
        4 * (m * ∑ x, m * ∑ y, (T x y - T' x y)) := by
  let P (f : V → ℝ) := ∀ x, f x ∈ Set.Icc (0 : ℝ) 1
  let Q (f g : V → ℝ) := m * ∑ x, f x * g x
  have hS (A : Finset V) : P (ind A) := by
    intro x
    unfold ind
    split <;> simp
  have hr' (x : V) : (m * ∑ y, T' x y) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hle x y) hm).trans (hr x)
  have h := path_iter_loss P (step m T) (step m T') Q
    (m * ∑ x, m * ∑ y, (T x y - T' x y))
    (fun f hf => step_interval hm T (fun x y => (hp x y).trans (hle x y)) hr f hf)
    (fun f hf => step_interval hm T' hp hr' f hf)
    (fun f g => congrArg (m * ·) (adjoint m hs f g))
    (step_loss T T' hle) 4 (ind S) (ind S') (hS S) (hS S')
  have q (g : V → ℝ) : Q (ind S) g = m * ∑ x ∈ S, g x := by
    simp [Q, ind, ite_mul]
  rw [q, q] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

end SarnakK.RobustSet
