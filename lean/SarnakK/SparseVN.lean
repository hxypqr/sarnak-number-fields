module

public import SarnakK.VonNeumann

/-!
# A sparse generalized von Neumann estimate

Let D contain the differences of all pairs of support points of f.
In each Cauchy–Schwarz step the outer correlation vanishes off D,
and the new distinguished function is still supported inside the
support of f. Restricting Jensen's inequality to D at every step
recovers the density factor with exponent 2^k - (k+1).

The discarded factors need only be invariant in the directions
used to eliminate them. Each may itself be a product of cube factors.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped BigOperators ComplexConjugate

private lemma expect_pow_on {G : Type} (D : Finset G) (f : G → ℝ)
    (hp : ∀ x, 0 ≤ f x) (n : ℕ) :
    (𝔼 x ∈ D, f x) ^ (2 ^ n) ≤ 𝔼 x ∈ D, f x ^ (2 ^ n) := by
  rcases D.eq_empty_or_nonempty with h | h
  · subst D
    simp
  induction n with
  | zero => simp
  | succ n ih =>
    have hsq (u : G → ℝ) : (𝔼 x ∈ D, u x) ^ 2 ≤ 𝔼 x ∈ D, u x ^ 2 := by
      simpa only [mul_one, one_pow, Finset.expect_const h] using
        (Finset.expect_mul_sq_le_sq_mul_sq D u (fun _ => 1))
    simp only [pow_succ (2 : ℕ) n, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (Finset.expect_nonneg (fun i _ => hp i)) _) ih 2).trans
      (hsq (fun i => f i ^ (2 ^ n)))

theorem sparse_avg_pow {G : Type} [Fintype G] (f : G → ℝ)
    (hp : ∀ x, 0 ≤ f x) (n : ℕ) (D : Finset G) (hz : ∀ x, x ∉ D → f x = 0) :
    (𝔼 x, f x) ^ (2 ^ n) ≤
      ((D.card : ℝ) / Fintype.card G) ^ (2 ^ n - 1) * (𝔼 x, f x ^ (2 ^ n)) := by
  let ρ := (D.card : ℝ) / Fintype.card G
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hD (u : G → ℝ) (hu : ∀ x, x ∉ D → u x = 0) :
      (𝔼 x, u x) = ρ * (𝔼 x ∈ D, u x) := by
    unfold ρ
    rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_subset (Finset.subset_univ D)
      (fun i _ hi => hu i hi), div_mul_eq_mul_div, Finset.card_mul_expect]
  have h2 : 0 < (2 : ℕ) ^ n := by positivity
  have he : ρ ^ (2 ^ n : ℕ) = ρ ^ (2 ^ n - 1 : ℕ) * ρ := by
    rw [← pow_succ, Nat.sub_add_cancel h2]
  rw [hD f hz, hD (fun i => f i ^ (2 ^ n)) (fun i hi => by
    rw [hz i hi, zero_pow h2.ne']), mul_pow, he, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (expect_pow_on D f hp n) hρ) (pow_nonneg hρ _)

variable {G X ι : Type} [AddCommGroup G] [Fintype G] [AddCommGroup X] [Fintype X]

theorem sparse_von_neumann (s : Finset ι) (hs : s.Nonempty)
    (L : X →+ G) (w : ι → X → ℂ)
    (ht : ∀ i ∈ s, ∃ t : G →+ X, (∀ h, L (t h) = h) ∧
      (∀ x h, w i (x + t h) = w i x))
    (hw : ∀ i ∈ s, ∀ x, ‖w i x‖ ≤ 1) (f : G → ℂ) (D : Finset G)
    (hd : ∀ x y, f x ≠ 0 → f y ≠ 0 → x - y ∈ D) :
    ‖𝔼 x : X, f (L x) * ∏ i ∈ s, w i x‖ ^ (2 ^ s.card) ≤
      ((D.card : ℝ) / Fintype.card G) ^ (2 ^ s.card - (s.card + 1)) *
        gowersPower (s.card - 1) f := by
  classical
  induction s using Finset.induction_on generalizing w f with
  | empty => simp at hs
  | @insert i s hi ih =>
    obtain ⟨t, htL, hB⟩ := ht i (Finset.mem_insert_self _ _)
    have hb (x : X) : ‖w i x‖ ≤ 1 := hw i (Finset.mem_insert_self _ _) _
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      simp only [Finset.card_insert_of_notMem hi, Finset.card_empty, zero_add, pow_one,
        show (2 : ℕ) - (1 + 1) = 0 by rfl, pow_zero, one_mul,
        gowersPower, Finset.prod_insert hi, Finset.prod_empty, mul_one]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [average_insert t (fun x => f (L x)) (w i) hB]
      refine (avg_norm _).trans (Finset.expect_le Finset.univ_nonempty (fun x _ => ?_))
      have hx : (𝔼 k, f (L (x + t k))) = 𝔼 y, f y := by
        refine Fintype.expect_equiv (Equiv.addLeft (L x)) _ _ (fun k => ?_)
        simp only [Equiv.coe_addLeft, map_add, htL]
      rw [norm_mul, hx]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb x)
    · let F (x : X) := f (L x) * ∏ j ∈ s, w j x
      let C (k : G) := 𝔼 x, F (x + t k) * conj (F x)
      have hF (x : X) : (f (L x) * ∏ j ∈ insert i s, w j x) = F x * w i x := by
        simp only [Finset.prod_insert hi, F]
        ring
      have hC (k : G) (hk : k ∉ D) : ‖C k‖ = 0 := by
        have hz (x : X) : F (x + t k) * conj (F x) = 0 := by
          by_cases hx : f (L x) = 0
          · simp [F, hx]
          have hx' : f (L (x + t k)) = 0 := by
            by_contra hn
            apply hk
            simpa only [map_add, htL, add_sub_cancel_left] using hd _ _ hn hx
          rw [show F (x + t k) = 0 from by unfold F; rw [hx', zero_mul], zero_mul]
        simp only [C, hz, Finset.expect_const_zero, norm_zero]
      have hcard : s.card = s.card - 1 + 1 :=
        (Nat.sub_add_cancel (Finset.card_pos.mpr h)).symm
      have hg : gowersPower s.card f = 𝔼 k, gowersPower (s.card - 1) (multiplicativeDiff f k) :=
        by conv_lhs => rw [hcard, gowersPower]
      have hlt (n : ℕ) : n < 2 ^ n := by
        induction n with
        | zero => simp
        | succ n hn => rw [pow_succ]; omega
      have hexp : (2 : ℕ) ^ (s.card + 1) - (s.card + 1 + 1) =
          (2 ^ s.card - 1) + (2 ^ s.card - (s.card + 1)) := by
        have := hlt s.card
        rw [pow_succ]
        omega
      have hsquare (x : ℝ) : x ^ (2 ^ (s.card + 1)) = (x ^ 2) ^ (2 ^ s.card) := by
        rw [pow_succ' (2 : ℕ) s.card, pow_mul]
      simp only [hF, Finset.card_insert_of_notMem hi, Nat.add_sub_cancel, hg, hsquare]
      refine (pow_le_pow_left₀ (sq_nonneg _) (cs_step t F (w i) hB hb) _).trans ?_
      refine (sparse_avg_pow (fun k => ‖C k‖) (fun _ => norm_nonneg _) s.card D hC).trans ?_
      rw [hexp, pow_add, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
      rw [Finset.mul_expect]
      refine Finset.expect_le_expect fun k _ => ?_
      let v (j : ι) := multiplicativeDiff (w j) (t k)
      have hv (j : ι) (hj : j ∈ s) (x : X) : ‖v j x‖ ≤ 1 := by
        have hbound := hw j (Finset.mem_insert_of_mem hj)
        simp only [v, multiplicativeDiff, norm_mul, RCLike.norm_conj]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hbound _)).trans (hbound _)
      have htv (j : ι) (hj : j ∈ s) : ∃ u : G →+ X,
          (∀ l, L (u l) = l) ∧ (∀ x l, v j (x + u l) = v j x) := by
        obtain ⟨u, huL, huj⟩ := ht j (Finset.mem_insert_of_mem hj)
        refine ⟨u, huL, fun x l => ?_⟩
        simp only [v, multiplicativeDiff, add_right_comm x (u l) (t k), huj]
      have he : C k = 𝔼 x, multiplicativeDiff f k (L x) * ∏ j ∈ s, v j x := by
        refine Finset.expect_congr rfl (fun x _ => ?_)
        simp only [F, map_add, htL, map_mul, map_prod, v, multiplicativeDiff,
          Finset.prod_mul_distrib]
        ring
      have hf (x : G) (hx : multiplicativeDiff f k x ≠ 0) : f x ≠ 0 := by
        intro hx'
        exact hx (by simp [multiplicativeDiff, hx'])
      rw [he]
      exact ih h v htv hv (multiplicativeDiff f k) (fun x y hx hy => hd x y (hf x hx) (hf y hy))

end SarnakK
