module

public import SarnakK.RealizeKCyclic

/-!
# An energy lower bound from interval uniformity

For a one-bounded function, the mean square dominates every unrooted
Gowers power. Zero extension to a cyclic group transfers this inequality
to positive intervals.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open scoped Classical BigOperators ComplexConjugate

variable {N k z : ℕ} {f : ℤ → ℝ}

theorem power_le_energy {G : Type} [AddCommGroup G] [Fintype G]
    (k : ℕ) {g : G → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) :
    gowersPower k g ≤ 𝔼 x, ‖g x‖^2 := by
  induction k generalizing g with
  | zero =>
    rw [gowersPower]
    refine (pow_le_pow_left₀ (norm_nonneg _) (avg_norm _) 2).trans ?_
    simpa only [mul_one,one_pow,Fintype.expect_const] using
      (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖g i‖) (fun _ => 1))
  | succ k ih =>
    rw [gowersPower]
    refine Finset.expect_le Finset.univ_nonempty (fun h _ => ?_)
    have hx (x : G) : ‖multiplicativeDiff g h x‖ ≤ ‖g x‖ := by
      rw [multiplicativeDiff,norm_mul,RCLike.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg _)
    exact (ih (fun x => (hx x).trans (hg x))).trans
      (Finset.expect_le_expect (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hx x) 2))

theorem cyclic_energy [NeZero N] (f : ℤ → ℝ) :
    (𝔼 x, ‖cyclic N f x‖^2) = (𝔼 n ∈ positiveInterval N, (f n)^2) / 2 := by
  have he (x : ZMod (2*N)) : ((‖cyclic N f x‖^2:ℝ):ℂ) =
      extendZero (positiveInterval N) (modMap N) (fun n => ((f n)^2:ℝ)) x := by
    unfold cyclic extendZero
    split <;> simp [sq_abs]
  apply Complex.ofReal_injective
  simp only [Finset.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,he,
    extendZero_sum (preserved N),Finset.card_univ,positive_card,ZMod.card,Nat.cast_mul,
    Nat.cast_ofNat,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  ring

theorem uniformity_energy (hN : 0 < N) (hz : 0 < z)
    (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1)
    (hu : (z:ℝ)⁻¹/2 ≤ boxUniformity (positiveInterval N) (k+1) f) :
    ((4*z:ℝ)⁻¹)^(2^(k+1):ℕ) ≤ 𝔼 n ∈ positiveInterval N, (f n)^2 := by
  let : NeZero N := ⟨hN.ne'⟩
  refine (cyclic_lower hz hu).trans ((power_le_energy k (cyclic_bound hf)).trans ?_)
  rw [cyclic_energy]
  exact div_le_self (Finset.expect_nonneg (fun _ _ => sq_nonneg _)) (by norm_num)

theorem sample_correlation (g : ℤ → ℂ)
    (hg : ∀ n ∈ positiveInterval N, g n = (f n:ℂ)) :
    ‖𝔼 n ∈ positiveInterval N, (f n:ℂ) * g n‖ =
      𝔼 n ∈ positiveInterval N, (f n)^2 := by
  have he : (𝔼 n ∈ positiveInterval N, (f n:ℂ) * g n) =
      ((𝔼 n ∈ positiveInterval N, (f n)^2 : ℝ) : ℂ) := by
    simp only [Finset.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast]
    congr 1
    exact Finset.sum_congr rfl (fun n hn => by rw [hg n hn,pow_two,Complex.ofReal_mul])
  rw [he,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Finset.expect_nonneg (fun _ _ => sq_nonneg _))]

end SarnakK.Hecke.CoordinateInverse
