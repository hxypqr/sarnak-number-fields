module

public import SarnakK.SpectralTruncation
public import SarnakK.SpectralAbsorption

/-!
# Trace of a retained spectral family

The positive kernel T is dominated by a constant plus an error E. The
operator estimate on E is applied to products of eigenfunctions. This
does not require a corresponding estimate on the absolute value of E.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V I : Type} [Fintype V] [Fintype I]

theorem lambda_energy (m : ℝ) (u : I → V → ℝ) (l : I → ℝ)
    (hn : ∀ i, (m * ∑ x, u i x ^ 2) = 1) :
    (m * ∑ x, ∑ i, l i ^ 2 * u i x ^ 2) = ∑ i, l i ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, hn, mul_one]

theorem trace_pairing (m : ℝ) (T : V → V → ℝ) (u : I → V → ℝ) (l : I → ℝ)
    (hn : ∀ i, (m * ∑ x, u i x ^ 2) = 1)
    (he : ∀ i x, step m T (u i) x = l i * u i x) :
    (m * ∑ x, m * ∑ y, T x y * (∑ i, l i * (u i x * u i y))) = ∑ i, l i ^ 2 := by
  have h (x : V) : (m * ∑ y, T x y * (∑ i, l i * (u i x * u i y))) =
      ∑ i, l i ^ 2 * u i x ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = (l i * u i x) * step m T (u i) x := by
        simp only [step, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by rw [he]; ring
  simp only [h]
  exact lambda_energy m u l hn

theorem kernel_cs (m : ℝ) (T J : V → V → ℝ) (hp : ∀ x y, 0 ≤ T x y)
    (hc : (m * ∑ x, m * ∑ y, T x y) ≤ 1) :
    (m * ∑ x, m * ∑ y, T x y * J x y) ^ 2 ≤
      m * ∑ x, m * ∑ y, T x y * J x y ^ 2 := by
  let w (p : V × V) := m ^ 2 * T p.1 p.2
  have hw (p : V × V) : 0 ≤ w p := mul_nonneg (sq_nonneg _) (hp _ _)
  have h1 : (∑ p, w p) ≤ 1 := by
    simpa only [w, Fintype.sum_prod_type, Finset.mul_sum, sq, mul_assoc] using hc
  have h := weighted_cs w (fun p => J p.1 p.2) hw
  have h0 : 0 ≤ ∑ p, w p * J p.1 p.2 ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (sq_nonneg _)
  have h2 := h.trans (mul_le_of_le_one_left h0 h1)
  simpa only [w, Fintype.sum_prod_type, Finset.mul_sum, sq, mul_assoc] using h2

theorem combination_energy (m : ℝ) (u : I → V → ℝ) (c : I → ℝ)
    (ho : ∀ i j, (m * ∑ x, u i x * u j x) = if i = j then (1 : ℝ) else 0) :
    (m * ∑ x, (∑ i, c i * u i x) ^ 2) = ∑ i, c i ^ 2 := by
  simp only [sq, mode_test, mode_pairing u ho]

theorem trace_hs (m : ℝ) (u : I → V → ℝ) (l : I → ℝ)
    (hn : ∀ i, (m * ∑ x, u i x ^ 2) = 1)
    (hrow : ∀ c : I → ℝ, (m * ∑ y, (∑ i, c i * u i y) ^ 2) = ∑ i, c i ^ 2) :
    (m * ∑ x, m * ∑ y, (∑ i, l i * (u i x * u i y)) ^ 2) = ∑ i, l i ^ 2 := by
  have h (x : V) : (m * ∑ y, (∑ i, l i * (u i x * u i y)) ^ 2) =
      ∑ i, l i ^ 2 * u i x ^ 2 := by
    simpa only [mul_pow, mul_assoc] using hrow (fun i => l i * u i x)
  simp only [h]
  exact lambda_energy m u l hn

omit [Fintype V] in
theorem trace_tensor (u : I → V → ℝ) (l : I → ℝ) (x y : V) :
    (∑ i, l i * (u i x * u i y)) ^ 2 =
      ∑ i, ∑ j, (l i * l j) * ((u i x * u j x) * (u i y * u j y)) := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_pair_swap {W : Type} [Fintype W] (f : V → I → W → ℝ) :
    (∑ x, ∑ i, ∑ j, f x i j) = ∑ i, ∑ j, ∑ x, f x i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem g_tensor (m : ℝ) (u : I → V → ℝ) (l : I → ℝ) :
    (∑ i, ∑ j, |l i * l j| * (m * ∑ x, (u i x * u j x) ^ 2)) =
      m * ∑ x, (∑ i, |l i| * u i x ^ 2) ^ 2 := by
  have h (x : V) : (∑ i, |l i| * u i x ^ 2) ^ 2 =
      ∑ i, ∑ j, |l i * l j| * (u i x * u j x) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [abs_mul]; ring
  simp only [h, Finset.mul_sum]
  rw [sum_pair_swap (fun x i j => m * (|l i * l j| * (u i x * u j x) ^ 2))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun x _ => by ring

theorem tensor_error_term (m ε : ℝ) (E : V → V → ℝ)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2))
    (b : ℝ) (f : V → ℝ) :
    (m * ∑ x, m * ∑ y, E x y * (b * (f x * f y))) ≤
      ε * (|b| * (m * ∑ x, f x ^ 2)) := by
  calc
    _ = b * (m * ∑ x, f x * step m E f x) := by
      simp only [step, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ |b * (m * ∑ x, f x * step m E f x)| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul, mul_left_comm ε]
      exact mul_le_mul_of_nonneg_left (hE f) (abs_nonneg _)

theorem kernel_domination {m C : ℝ} (hm : 0 ≤ m) (T E J : V → V → ℝ)
    (ht : ∀ x y, T x y ≤ C + E x y) :
    (m * ∑ x, m * ∑ y, T x y * J x y ^ 2) ≤
      C * (m * ∑ x, m * ∑ y, J x y ^ 2) + (m * ∑ x, m * ∑ y, E x y * J x y ^ 2) := by
  calc
    _ ≤ m * ∑ x, m * ∑ y, (C + E x y) * J x y ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hm
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (ht x y) (sq_nonneg _)) hm
    _ = _ := by
      simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem tensor_exchange (m : ℝ) (E J : V → V → ℝ) (l : I → ℝ) (f : I → I → V → ℝ)
    (h : ∀ x y, J x y ^ 2 = ∑ i, ∑ j, (l i * l j) * (f i j x * f i j y)) :
    (m * ∑ x, m * ∑ y, E x y * J x y ^ 2) =
      ∑ i, ∑ j, m * ∑ x, m * ∑ y, E x y * ((l i * l j) * (f i j x * f i j y)) := by
  have swap (g : V → V → I → I → ℝ) :
      (∑ x, ∑ y, ∑ i, ∑ j, g x y i j) = ∑ i, ∑ j, ∑ x, ∑ y, g x y i j := by
    have h1 (x : V) := sum_pair_swap (g x)
    simp only [h1]
    exact sum_pair_swap (fun x i j => ∑ y, g x y i j)
  simp only [h, Finset.mul_sum]
  exact swap (fun x y i j => m * (m * (E x y * ((l i * l j) * (f i j x * f i j y)))))

theorem trace_error (m ε : ℝ) (E : V → V → ℝ)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2))
    (u : I → V → ℝ) (l : I → ℝ) :
    (m * ∑ x, m * ∑ y, E x y * (∑ i, l i * (u i x * u i y)) ^ 2) ≤
      ε * (m * ∑ x, (∑ i, |l i| * u i x ^ 2) ^ 2) := by
  rw [tensor_exchange m E (fun x y => ∑ i, l i * (u i x * u i y)) l
      (fun i j x => u i x * u j x) (trace_tensor u l),
    ← g_tensor m u l]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    tensor_error_term m ε E hE (l i * l j) (fun x => u i x * u j x)

/-- Uniform bound for M₂ from entrywise majorization by C + E and a
quadratic form estimate for E. The hypotheses on the cutoff are explicit. -/
theorem retained_trace_bound {m C ε a : ℝ} (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1)
    (hc : 0 ≤ C) (he : 0 ≤ ε) (ha : 0 < a)
    (hsmall : 2 * ε ≤ a ^ 2) (hs : 4 * C * ε ≤ a ^ 4)
    (T E : V → V → ℝ) (ht : ∀ x y, 0 ≤ T x y)
    (hr : ∀ x, (m * ∑ y, T x y) ≤ 1) (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2))
    (u : I → V → ℝ) (l : I → ℝ)
    (ho : ∀ i j, (m * ∑ x, u i x * u j x) = if i = j then (1 : ℝ) else 0)
    (heig : ∀ i x, step m T (u i) x = l i * u i x)
    (hkeep : ∀ i, a ≤ |l i|) : (∑ i, l i ^ 2) ≤ 2 * C := by
  let G (x : V) := ∑ i, |l i| * u i x ^ 2
  let J (x y : V) := ∑ i, l i * (u i x * u i y)
  have hn (i : I) : (m * ∑ x, u i x ^ 2) = 1 := by simpa [sq] using ho i i
  have hg (x : V) : 0 ≤ G x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have ht2 (i : I) : a ^ 2 ≤ l i ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ ha.le (hkeep i) 2
  have hg1 : a * (m * ∑ x, G x) ≤ ∑ i, l i ^ 2 := by
    unfold G
    rw [g_mass m u l hn]
    exact kept_l1 l hkeep
  have hg2 : a ^ 2 * (m * ∑ x, G x ^ 2) ≤
      C * (m * ∑ x, G x) ^ 2 + ε * (m * ∑ x, G x ^ 2) := by
    have hrow := spectral_row hm T ht hr u l ht2 heig
    refine (g_energy hm T G hg hrow).trans ?_
    refine (dominated_pair hm T (fun _ _ => C) E hdom G hg).trans ?_
    exact add_le_add (bounded_pair hm (fun _ _ => C) (fun _ _ => le_rfl) G hg)
      ((le_abs_self _).trans (hE G))
  have hcontrol := g_absorb ha.le hc
    (mul_nonneg hm (Finset.sum_nonneg fun x _ => hg x))
    (mul_nonneg hm (Finset.sum_nonneg fun x _ => sq_nonneg (G x))) hsmall hg1 hg2
  refine trace_absorb ha he hc hs hcontrol ?_
  have hcs := kernel_cs m T J ht (kernel_mass_cap hm hcap T hr)
  have hJ : (m * ∑ x, m * ∑ y, T x y * J x y) = ∑ i, l i ^ 2 :=
    trace_pairing m T u l hn heig
  rw [hJ] at hcs
  refine (hcs.trans (kernel_domination hm T E J hdom)).trans ?_
  have hhs : (m * ∑ x, m * ∑ y, J x y ^ 2) = ∑ i, l i ^ 2 :=
    trace_hs m u l hn (fun c => combination_energy m u c ho)
  rw [hhs]
  exact add_le_add le_rfl (trace_error m ε E hE u l)

/-- The robust four-step estimate from the original kernel hypotheses.
In particular no eigenbasis, trace bound or estimate for the Gram
density is part of the input. -/
theorem paths_of_majorant {m d a κ σ h C ε : ℝ}
    (hm : 0 < m) (hV : 0 < (Fintype.card V : ℝ)) (hcap : m * Fintype.card V ≤ 1)
    (hd : 0 ≤ d) (hκ : 0 < κ) (hσ : 0 < σ) (hh : 0 ≤ h)
    (hc : 0 ≤ C) (he : 0 ≤ ε) (ha : 0 < a)
    (hε : 2 * ε ≤ a ^ 2) (hC : 4 * C * ε ≤ a ^ 4)
    (T E : V → V → ℝ) (ht : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, d ≤ m * ∑ y, T x y) (h1 : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2))
    (hsmall : a ^ 2 ≤ m * Fintype.card V * d ^ 2)
    (hden : (1 + 2 * C) ^ 2 * (4 * κ + h) ≤ (m * Fintype.card V * d ^ 2 - a ^ 2) ^ 2) :
    ∃ A : Finset V, κ ≤ mass m A ∧ ∀ S ⊆ A, ∀ S' ⊆ A,
      σ ≤ mass m S → σ ≤ mass m S' →
      (max 0 (h * ((κ * σ ^ 2 / 100) * σ ^ 2 / 2) - a ^ 2 / 2)) ^ 2 ≤
        m * ∑ x ∈ S, step m T (step m T (two m T S')) x := by
  obtain ⟨u, l, ho, hex⟩ := weighted_spectrum hm T hs
  let K := Finset.univ.filter fun i => a ≤ |l i|
  have hb : (∑ i : ↥K, l i.val ^ 2) ≤ 2 * C :=
    retained_trace_bound hm.le hcap hc he ha hε hC T E ht h1 hdom hE
      (fun i : ↥K => u i.val) (fun i => l i.val) (restrict_orthogonality u ho K)
      (fun i => eigen_equation T u l ho hex i.val)
      (fun i => (Finset.mem_filter.mp i.property).2)
  refine paths_of_truncation hm hV hcap hd hκ hσ hh T ht hs hr u l ho hex hsmall ?_
  refine le_trans ?_ hden
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg (mul_nonneg hm.le hV.le)
      (Finset.sum_nonneg (s := (Finset.univ : Finset ↥K)) fun i _ => sq_nonneg (l i.val)))
      (add_le_add hcap hb) 2) (by positivity)

end SarnakK.RobustSet
