module

public import Mathlib

/-!
# A generalized von Neumann estimate on finite additive groups

Each unwanted form is killed along a direction on which the distinguished
form runs uniformly over G. No field structure or division by the order
of an element is required. The proof keeps the exact power of two.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped BigOperators ComplexConjugate

variable {G X ι : Type} [AddCommGroup G] [Fintype G] [AddCommGroup X] [Fintype X]

def multiplicativeDiff (f : G → ℂ) (h x : G) : ℂ := f (x+h) * conj (f x)

/-- Index n corresponds to the power 2^(n+1) of the U^(n+1) norm. -/
def gowersPower : ℕ → (G → ℂ) → ℝ
  | 0, f => ‖𝔼 x, f x‖ ^ 2
  | n+1, f => 𝔼 h : G, gowersPower n (multiplicativeDiff f h)

private lemma avg_norm (f : G → ℂ) : ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

private lemma avg_sq (f : G → ℝ) : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  simpa only [mul_one, one_pow, Fintype.expect_const] using
    (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => 1))

private lemma avg_pow (f : G → ℝ) (hp : ∀ x, 0 ≤ f x) (n : ℕ) :
    (𝔼 x, f x) ^ (2 ^ n) ≤ 𝔼 x, f x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ (2 : ℕ) n, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (Finset.expect_nonneg (fun i _ => hp i)) _) ih 2).trans
      (avg_sq (fun i => f i ^ (2 ^ n)))

private lemma translate_avg (f : G → ℂ) (h : G) :
    (𝔼 x, f (x + h)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight h) _ _ (fun _ => rfl)

private lemma average_insert (t : G →+ X) (F B : X → ℂ)
    (hB : ∀ x h, B (x + t h) = B x) :
    (𝔼 x, F x * B x) = 𝔼 x, (𝔼 h, F (x + t h)) * B x := by
  simp only [Finset.expect_mul]
  rw [Finset.expect_comm]
  conv_lhs => rw [← Fintype.expect_const (ι := G) (𝔼 x, F x * B x)]
  refine Finset.expect_congr rfl (fun h _ => ?_)
  simpa only [hB] using (translate_avg (fun x => F x * B x) (t h)).symm

private lemma avg_energy (t : G →+ X) (F : X → ℂ) :
    ((𝔼 x, ‖𝔼 h, F (x + t h)‖ ^ 2 : ℝ) : ℂ) =
      𝔼 h, 𝔼 x, F (x + t h) * conj (F x) := by
  let A (x : X) := 𝔼 h, F (x + t h)
  have ht (x : X) (k : G) : A (x + t k) = A x := by
    refine Fintype.expect_equiv (Equiv.addLeft k) _ _ (fun h => ?_)
    simp only [Equiv.coe_addLeft, map_add, add_assoc]
  have hc (x : X) : conj (A x) = 𝔼 h, conj (F (x + t h)) := by
    simp only [A, Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  have he : (𝔼 x, conj (F x) * A x) = 𝔼 x, conj (A x) * A x := by
    simpa only [← hc] using (average_insert t (fun x => conj (F x)) A ht)
  calc
    _ = 𝔼 x, conj (A x) * A x := by
      have h (x : X) : conj (A x) * A x = ((‖A x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [h]
      simp only [A, Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]
    _ = 𝔼 x, conj (F x) * A x := he.symm
    _ = 𝔼 x, (𝔼 h, F (x + t h)) * conj (F x) :=
      Finset.expect_congr rfl (fun _ _ => mul_comm _ _)
    _ = _ := by simp only [Finset.expect_mul]; rw [Finset.expect_comm]

private lemma cs_step (t : G →+ X) (F B : X → ℂ)
    (hB : ∀ x h, B (x + t h) = B x) (hb : ∀ x, ‖B x‖ ≤ 1) :
    ‖𝔼 x, F x * B x‖ ^ 2 ≤ 𝔼 h, ‖𝔼 x, F (x + t h) * conj (F x)‖ := by
  let A (x : X) := 𝔼 h, F (x + t h)
  have h : ‖𝔼 x, F x * B x‖ ≤ 𝔼 x, ‖A x‖ := by
    rw [average_insert t F B hB]
    refine (avg_norm _).trans (Finset.expect_le_expect (fun x _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb x)
  refine ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans (avg_sq _)).trans ?_
  have hpos : 0 ≤ 𝔼 x, ‖A x‖ ^ 2 := Finset.expect_nonneg (fun _ _ => sq_nonneg _)
  have H := avg_norm (fun h => 𝔼 x, F (x + t h) * conj (F x))
  rw [← avg_energy t F, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at H
  exact H

/-- Finite-group generalized von Neumann. The distinguished function f
need not be bounded by one. Only the discarded factors need this bound. -/
theorem generalized_von_neumann (s : Finset ι) (hs : s.Nonempty)
    (L : X →+ G) (φ : ι → X →+ G)
    (ht : ∀ i ∈ s, ∃ t : G →+ X, (∀ h, L (t h) = h) ∧ (∀ h, φ i (t h) = 0))
    (f : G → ℂ) (w : ι → G → ℂ) (hw : ∀ i ∈ s, ∀ x, ‖w i x‖ ≤ 1) :
    ‖𝔼 x : X, f (L x) * ∏ i ∈ s, w i (φ i x)‖ ^ (2 ^ s.card) ≤
      gowersPower (s.card - 1) f := by
  classical
  induction s using Finset.induction_on generalizing f w with
  | empty => simp at hs
  | @insert i s hi ih =>
    obtain ⟨t, htL, hti⟩ := ht i (Finset.mem_insert_self _ _)
    let B (x : X) := w i (φ i x)
    have hb (x : X) : ‖B x‖ ≤ 1 := hw i (Finset.mem_insert_self _ _) _
    have hB (x : X) (h : G) : B (x + t h) = B x := by simp [B, hti]
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      simp only [Finset.card_insert_of_notMem hi, Finset.card_empty, zero_add, pow_one,
        Nat.sub_self, gowersPower, Finset.prod_insert hi, Finset.prod_empty, mul_one]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [average_insert t (fun x => f (L x)) B hB]
      refine (avg_norm _).trans (Finset.expect_le Finset.univ_nonempty (fun x _ => ?_))
      have hx : (𝔼 k, f (L (x + t k))) = 𝔼 y, f y := by
        refine Fintype.expect_equiv (Equiv.addLeft (L x)) _ _ (fun k => ?_)
        simp only [Equiv.coe_addLeft, map_add, htL]
      rw [norm_mul, hx]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb x)
    · let F (x : X) := f (L x) * ∏ j ∈ s, w j (φ j x)
      let C (k : G) := 𝔼 x, F (x + t k) * conj (F x)
      have hF (x : X) : (f (L x) * ∏ j ∈ insert i s, w j (φ j x)) = F x * B x := by
        simp only [Finset.prod_insert hi, F, B]
        ring
      have hcard : s.card = s.card - 1 + 1 := (Nat.sub_add_cancel
        (Finset.card_pos.mpr h)).symm
      have hg : gowersPower s.card f = 𝔼 k, gowersPower (s.card - 1) (multiplicativeDiff f k) :=
        by conv_lhs => rw [hcard, gowersPower]
      simp only [hF, Finset.card_insert_of_notMem hi, Nat.add_sub_cancel, hg,
        pow_succ' (2 : ℕ) s.card, pow_mul]
      refine (pow_le_pow_left₀ (sq_nonneg _) (cs_step t F B hB hb) _).trans ?_
      refine (avg_pow (fun k => ‖C k‖) (fun _ => norm_nonneg _) s.card).trans ?_
      refine Finset.expect_le_expect (fun k _ => ?_)
      let v (j : ι) := multiplicativeDiff (w j) (φ j (t k))
      have hv (j : ι) (hj : j ∈ s) (x : G) : ‖v j x‖ ≤ 1 := by
        have hbound := hw j (Finset.mem_insert_of_mem hj)
        simp only [v, multiplicativeDiff, norm_mul, RCLike.norm_conj]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hbound _)).trans (hbound _)
      have he : C k = 𝔼 x, multiplicativeDiff f k (L x) * ∏ j ∈ s, v j (φ j x) := by
        refine Finset.expect_congr rfl (fun x _ => ?_)
        simp only [F, map_add, htL, map_mul, map_prod, v, multiplicativeDiff,
          Finset.prod_mul_distrib]
        ring
      rw [he]
      exact ih h (fun j hj => ht j (Finset.mem_insert_of_mem hj)) _ v hv

theorem gowersPower_nonneg (n : ℕ) (f : G → ℂ) : 0 ≤ gowersPower n f := by
  induction n generalizing f with
  | zero => rw [gowersPower]; exact sq_nonneg _
  | succ n ih => rw [gowersPower]; exact Finset.expect_nonneg (fun _ _ => ih _)

/-- Monotonicity with the normalization of the iterated derivatives. -/
theorem gowersPower_sq_le (n : ℕ) (f : G → ℂ) :
    (gowersPower n f) ^ 2 ≤ gowersPower (n+1) f := by
  induction n generalizing f with
  | zero =>
    have he := avg_energy (AddMonoidHom.id G) f
    have hu (x : G) : (𝔼 h, f (x + h)) = 𝔼 y, f y :=
      Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
    simp only [AddMonoidHom.id_apply, hu, Fintype.expect_const] at he
    have h := avg_norm (fun h => 𝔼 x, f (x + h) * conj (f x))
    rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
    simp only [gowersPower, multiplicativeDiff]
    exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans (avg_sq _)
  | succ n ih =>
    conv_lhs => rw [gowersPower]
    conv_rhs => rw [gowersPower]
    exact (avg_sq _).trans (Finset.expect_le_expect (fun _ _ => ih _))

theorem le_gowersPower_of_le {f : G → ℂ} {x : ℝ} (hx : 0 ≤ x) {m n : ℕ}
    (hmn : m ≤ n) (hm : x ^ (2 ^ (m + 1)) ≤ gowersPower m f) :
    x ^ (2 ^ (n + 1)) ≤ gowersPower n f := by
  induction n, hmn using Nat.le_induction with
  | base => exact hm
  | succ n _ ih =>
    rw [pow_succ (2 : ℕ) (n+1), pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg hx _) ih 2).trans (gowersPower_sq_le n f)

end SarnakK
