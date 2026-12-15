module

public import SarnakK.SpectralTail

/-!
# Energy and absorption for the retained spectrum

Here G is the sum of |λ| times the squared eigenfunctions and M is the
sum of the squared eigenvalues. We keep the powers of the cutoff explicit.
The error absorption argument also works for a zero-dimensional subspace.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V I : Type} [Fintype V] [Fintype I]

theorem kept_l1 {a : ℝ} (l : I → ℝ) (ha : ∀ i, a ≤ |l i|) :
    a * (∑ i, |l i|) ≤ ∑ i, l i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right (ha i) (abs_nonneg (l i))

theorem g_mass (m : ℝ) (u : I → V → ℝ) (l : I → ℝ)
    (hn : ∀ i, (m * ∑ x, u i x ^ 2) = 1) :
    (m * ∑ x, ∑ i, |l i| * u i x ^ 2) = ∑ i, |l i| := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, hn, mul_one]

theorem g_energy {m a : ℝ} (hm : 0 ≤ m) (T : V → V → ℝ) (G : V → ℝ)
    (hp : ∀ x, 0 ≤ G x) (hr : ∀ x, a ^ 2 * G x ≤ step m T G x) :
    a ^ 2 * (m * ∑ x, G x ^ 2) ≤ m * ∑ x, G x * step m T G x := by
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [sq (G x), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hr x) (hp x)

theorem bounded_pair {m C : ℝ} (hm : 0 ≤ m) (B : V → V → ℝ)
    (hB : ∀ x y, B x y ≤ C) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (m * ∑ x, f x * step m B f x) ≤ C * (m * ∑ x, f x) ^ 2 := by
  have hh (x : V) : step m B f x ≤ C * (m * ∑ y, f y) := by
    rw [step, mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ hm
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hB x y) (hf y)
  calc
    _ ≤ m * ∑ x, f x * (C * (m * ∑ y, f y)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hh x) (hf x)) hm
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem dominated_pair {m : ℝ} (hm : 0 ≤ m) (T B E : V → V → ℝ)
    (ht : ∀ x y, T x y ≤ B x y + E x y) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (m * ∑ x, f x * step m T f x) ≤
      (m * ∑ x, f x * step m B f x) + (m * ∑ x, f x * step m E f x) := by
  have h (x : V) : step m T f x ≤ step m B f x + step m E f x := by
    simp only [step, ← mul_add, ← Finset.sum_add_distrib, ← add_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (ht x y) (hf y)) hm
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hm
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h x) (hf x)

theorem g_absorb {a ε C G₁ G₂ M : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (h1 : 0 ≤ G₁) (h2 : 0 ≤ G₂) (he : 2 * ε ≤ a ^ 2)
    (hm : a * G₁ ≤ M) (hg : a ^ 2 * G₂ ≤ C * G₁ ^ 2 + ε * G₂) :
    a ^ 6 * G₂ ≤ 2 * C * a ^ 2 * M ^ 2 := by
  have h : a ^ 2 * G₂ ≤ 2 * C * G₁ ^ 2 := by
    linarith only [hg, mul_le_mul_of_nonneg_right he h2]
  calc
    _ = a ^ 4 * (a ^ 2 * G₂) := by ring
    _ ≤ a ^ 4 * (2 * C * G₁ ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * C * a ^ 2 * (a * G₁) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg ha h1) hm 2) (by positivity)

theorem trace_absorb {C M ε G₂ a : ℝ} (ha : 0 < a) (he : 0 ≤ ε)
    (hc : 0 ≤ C) (hs : 4 * C * ε ≤ a ^ 4)
    (hg : a ^ 6 * G₂ ≤ 2 * C * a ^ 2 * M ^ 2)
    (ht : M ^ 2 ≤ C * M + ε * G₂) : M ≤ 2 * C := by
  have hx : 2 * ε * G₂ ≤ M ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < a ^ 6 by positivity)
    calc
      _ = 2 * ε * (a ^ 6 * G₂) := by ring
      _ ≤ 2 * ε * (2 * C * a ^ 2 * M ^ 2) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 4 * C * ε * (a ^ 2 * M ^ 2) := by ring
      _ ≤ a ^ 4 * (a ^ 2 * M ^ 2) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by ring
  by_contra! h
  have hp : 0 < M := lt_of_le_of_lt (by positivity) h
  linarith only [ht, hx, mul_lt_mul_of_pos_right h hp]

theorem kernel_mass_cap {m : ℝ} (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1)
    (T : V → V → ℝ) (hr : ∀ x, (m * ∑ y, T x y) ≤ 1) :
    (m * ∑ x, m * ∑ y, T x y) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    fun x _ => hr x) hm
  exact h.trans (by simpa using hcap)

theorem vertex_mass_lower {m₀ C ε d : ℝ} (hp : 0 < m₀) (he : 2 * ε ≤ d)
    (h : d * m₀ ≤ C * m₀ ^ 2 + ε * m₀) : d ≤ 2 * C * m₀ := by
  apply le_of_mul_le_mul_right _ hp
  linarith only [h, mul_le_mul_of_nonneg_right he hp.le]

theorem density_scale {b M m₀ d c δ κ h : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hp : 0 ≤ 4 * κ + h) (hM : b ≤ M) (hm : c * d ≤ m₀)
    (herr : 2 * δ ≤ c * d ^ 3)
    (hscale : M ^ 2 * (4 * κ + h) ≤ (c * d ^ 3 / 2) ^ 2) :
    b ^ 2 * (4 * κ + h) ≤ (m₀ * d ^ 2 - δ) ^ 2 := by
  have hl : c * d ^ 3 / 2 ≤ m₀ * d ^ 2 - δ := by
    linarith only [herr, mul_le_mul_of_nonneg_right hm (sq_nonneg d)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hM 2) hp).trans
    (hscale.trans (pow_le_pow_left₀ (by positivity) hl 2))

end SarnakK.RobustSet
