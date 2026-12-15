module

public import SarnakK.FirstExit
public import SarnakK.SpectralAbsorption

/-!
# Cumulative losses in the pruning process

Charge a newly pruned vertex for deleted incident edges and edges into
the already pruned set. Each vertex is charged once. The estimate uses
the total external deletion kernel, with no factor for the number of
rounds.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type} [Fintype V]

theorem internal_edge_mass {m C η : ℝ} (hm : 0 ≤ m) (T E : V → V → ℝ)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ η * (m * ∑ x, f x ^ 2))
    (R : Finset V) :
    (m * ∑ x ∈ R, m * ∑ y ∈ R, T x y) ≤ C * mass m R ^ 2 + η * mass m R := by
  have hf (x : V) : 0 ≤ ind R x := by unfold ind; split <;> norm_num
  have h := (dominated_pair hm T (fun _ _ => C) E hdom (ind R) hf).trans
    (add_le_add (bounded_pair hm (fun _ _ => C) (fun _ _ => le_rfl) (ind R) hf)
      ((le_abs_self _).trans (hE (ind R))))
  have hsq (x : V) : ind R x ^ 2 = ind R x := by unfold ind; split <;> norm_num
  have hind : (m * ∑ x, ind R x) = mass m R := by simp [ind, mass]
  rw [subset_energy] at h
  simpa only [hsq, hind] using h

/-- A vertex in R(n+1) that was absent from R(n) must have lost
at least half its required degree. Monotonicity lets us charge at
the final set R(n) without summing over times. -/
theorem pruning_charges {m t e : ℝ} (hm : 0 ≤ m)
    (T D : V → V → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hD : ∀ x y, 0 ≤ D x y)
    (hext : (m * ∑ x, m * ∑ y, D x y) ≤ e)
    (R : ℕ → Finset V) (h0 : R 0 = ∅) (hinc : ∀ n, R n ⊆ R (n + 1))
    (hnew : ∀ n, ∀ x ∈ R (n + 1), x ∉ R n →
      t / 2 ≤ (m * ∑ y, D x y) + (m * ∑ y ∈ R n, T x y)) (n : ℕ) :
    t / 2 * mass m (R n) ≤ e + (m * ∑ x ∈ R n, m * ∑ y ∈ R n, T x y) := by
  have h (k : ℕ) : ∀ x ∈ R k,
      t / 2 ≤ (m * ∑ y, D x y) + (m * ∑ y ∈ R k, T x y) := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      intro x hx
      have ho : t / 2 ≤ (m * ∑ y, D x y) + (m * ∑ y ∈ R k, T x y) := by
        by_cases hx' : x ∈ R k
        · exact ih x hx'
        · exact hnew k x hx hx'
      exact ho.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (hinc k) (fun y _ _ => hT x y)) hm))
  have hu : (m * ∑ x ∈ R n, m * ∑ y, D x y) ≤ e := by
    refine le_trans ?_ hext
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun x _ _ => mul_nonneg hm
        (Finset.sum_nonneg fun y _ => hD x y))) hm
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (h n)) hm
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, mul_add] at hsum
  unfold mass
  linarith only [hsum, hu]

theorem pruned_mass {m t C ε e b : ℝ} (hm : 0 ≤ m) (ht : 0 < t)
    (hc : 0 ≤ C) (he : 0 ≤ e) (hε : 8 * C * ε ≤ t) (hb : 8 * C * b ≤ t)
    (hgap : 4 * e + t * m ≤ t * b)
    (T D E : V → V → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hD : ∀ x y, 0 ≤ D x y)
    (hext : (m * ∑ x, m * ∑ y, D x y) ≤ e)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ C * ε * (m * ∑ x, f x ^ 2))
    (R : ℕ → Finset V) (h0 : R 0 = ∅) (hinc : ∀ n, R n ⊆ R (n + 1))
    (hone : ∀ n, (R (n + 1)).card ≤ (R n).card + 1)
    (hnew : ∀ n, ∀ x ∈ R (n + 1), x ∉ R n →
      t / 2 ≤ (m * ∑ y, D x y) + (m * ∑ y ∈ R n, T x y)) (n : ℕ) :
    t * mass m (R n) ≤ 4 * e := by
  refine prune_uniform ht hc he hε hb hgap (fun k => mass m (R k))
    (by simp [mass, h0]) (fun _ => mul_nonneg hm (Nat.cast_nonneg _)) ?_ ?_ n
  · intro k
    have hcast : ((R (k + 1)).card : ℝ) ≤ (R k).card + (1 : ℝ) := by
      exact_mod_cast hone k
    simpa only [mass, mul_add, mul_one] using mul_le_mul_of_nonneg_left hcast hm
  · intro k
    have h := pruning_charges hm T D hT hD hext R h0 hinc hnew k
    have h' := internal_edge_mass hm T E hdom hE (R k)
    linarith only [h, h']

theorem pruned_edge_loss {m e : ℝ} (hm : 0 ≤ m)
    (T T' D : V → V → ℝ) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (hp : ∀ x y, 0 ≤ T' x y) (hle : ∀ x y, T' x y ≤ T x y)
    (hD : ∀ x y, 0 ≤ D x y) (hext : (m * ∑ x, m * ∑ y, D x y) ≤ e)
    (R : Finset V) (hout : ∀ x ∉ R, ∀ y ∉ R, T x y - T' x y ≤ D x y) :
    (m * ∑ x, m * ∑ y, (T x y - T' x y)) ≤ e + 2 * mass m R := by
  have h := incident_loss hm T (fun x y => (hp x y).trans (hle x y)) hs hr R
  refine le_trans ?_ (add_le_add hext h)
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hm
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hm
  split
  · linarith only [hp x y, hD x y]
  · rename_i hxy
    rw [add_zero]
    exact hout x (fun hx => hxy (Or.inl hx)) y (fun hy => hxy (Or.inr hy))

/-- From the cumulative pruned-mass bound to the surviving four-step
estimate. D counts the external edge losses over all rounds. -/
theorem pruned_path_floor {m t e β : ℝ} (hm : 0 ≤ m) (ht : 0 < t)
    (T T' D : V → V → ℝ) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (hp : ∀ x y, 0 ≤ T' x y) (hle : ∀ x y, T' x y ≤ T x y)
    (hD : ∀ x y, 0 ≤ D x y) (hext : (m * ∑ x, m * ∑ y, D x y) ≤ e)
    (R : Finset V) (hout : ∀ x ∉ R, ∀ y ∉ R, T x y - T' x y ≤ D x y)
    (hmass : t * mass m R ≤ 4 * e) (hsmall : 16 * (e + 2 * (4 * e / t)) ≤ β)
    (S S' : Finset V)
    (hfull : 3 / 4 * β ≤ m * ∑ x ∈ S, step m T (step m T (two m T S')) x) :
    β / 2 ≤ m * ∑ x ∈ S, step m T' (step m T' (two m T' S')) x := by
  have hR : mass m R ≤ 4 * e / t :=
    (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact hmass)
  have h := pruned_edge_loss hm T T' D hs hr hp hle hD hext R hout
  have hl := four_step_loss hm T T' hs hp hle hr S S'
  linarith only [hR, h, hl, hsmall, hfull]

end SarnakK.RobustSet
