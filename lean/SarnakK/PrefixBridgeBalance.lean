module

public import SarnakK.SeedBalance

/-!
# Balancing prefix generators and selecting the two window sizes

The seed balancing estimate controls the operator norm uniformly
in terms of the absolute norm of the generated ideal. The lower
window is chosen once per cell tuple, before the top scale. The
upper cube then has a dyadic side at that scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Hecke Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem prefix_balancing (e : Coordinates K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : 𝓞 K, x ≠ 0 → ∃ η : (𝓞 K)ˣ,
      (3 * ‖timeMul e ((η : 𝓞 K) * x)‖)^dK ≤ C * Ideal.absNorm (Ideal.span {x}) := by
  obtain ⟨B,_,h⟩ := seed_balancing e
  refine ⟨max 1 ((3*B)^dK),le_max_left _ _,?_⟩
  intro x hx
  obtain ⟨η,r,_,hr,hb,_⟩ := h x hx
  refine ⟨η,?_⟩
  calc
    _ ≤ ((3*B)*r)^dK :=
      pow_le_pow_left₀ (by positivity) (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hb (by norm_num)) _
    _ = (3*B)^dK * (Ideal.absNorm (Ideal.span {x}) : ℝ) := by rw [mul_pow,hr]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

theorem prefix_dyadic_volume {D : ℕ} (hd : 0 < D) {X : ℝ} (hx : 1 ≤ X) :
    ∃ n : ℕ, X ≤ ((2^n : ℕ) : ℝ)^D ∧ ((2^n : ℕ) : ℝ)^D ≤ 2^D * X := by
  obtain ⟨n,hn,hl⟩ := exists_nat_pow_near hx
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hd.ne')
  refine ⟨n+1,?_⟩
  push_cast
  rw [← pow_mul,Nat.mul_comm (n+1),pow_mul]
  refine ⟨hl.le,?_⟩
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem prefix_scaled_width {D : ℕ} (hd : 0 < D) {C H V : ℝ}
    (hc : 1 ≤ C) (hv : 1 ≤ V) (hh : V ≤ H)
    {k L N : ℕ} (hk : (k : ℝ)^D ≤ 2^D * (C*V))
    (hL : (N : ℝ)^D * H ≤ (L : ℝ)^D) :
    (k : ℝ) * N ≤ (2*C) * L := by
  have hc' : C ≤ C^D := by
    simpa only [pow_one] using pow_le_pow_right₀ hc (show 1 ≤ D from hd)
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd.ne').mp ?_
  rw [mul_pow,mul_pow,mul_pow]
  calc
    _ ≤ 2^D * (C^D*H) * (N : ℝ)^D :=
      mul_le_mul_of_nonneg_right (hk.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hc' hh (by linarith) (by positivity)) (by positivity))) (by positivity)
    _ = 2^D * C^D * ((N : ℝ)^D * H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)

theorem prefix_window_sizes {D : ℕ} (hd : 0 < D) {ι α : Type}
    (g : α → ι) (v : α → ℝ) (hv : ∀ a, 0 ≤ v a)
    (s H : ι → ℝ) {C : ℝ} (hc : 1 ≤ C) (hs : ∀ j, 1 ≤ s j)
    (hh : ∀ j, s j ≤ H j) (hshape : ∀ a, (3*v a)^D ≤ C*s (g a)) :
    ∃ k : ι → ℕ, (∀ j, 0 < k j) ∧ (∀ a, 3*v a ≤ k (g a)) ∧
      (∀ j, s j ≤ (k j : ℝ)^D) ∧
      (∀ j, (k j : ℝ)^D ≤ (2^D*C) * s j) ∧
      ∀ N : ℕ, 0 < N → ∃ n : ι → ℕ, ∀ j,
        (k j : ℝ)*N ≤ 2*C*((2^(n j) : ℕ) : ℝ) ∧
        (N : ℝ)^D * H j ≤ ((2^(n j) : ℕ) : ℝ)^D ∧
        ((2^(n j) : ℕ) : ℝ)^D ≤ 2^D * ((N : ℝ)^D * H j) := by
  choose t ht ht' using fun j =>
    prefix_dyadic_volume hd (one_le_mul_of_one_le_of_one_le hc (hs j))
  refine ⟨fun j => 2^(t j),fun j => by positivity,?_,?_,?_,?_⟩
  · intro a
    have ha := hv a
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd.ne').mp
      ((hshape a).trans (ht _))
  · intro j
    exact (le_mul_of_one_le_left (zero_le_one.trans (hs j)) hc).trans (ht j)
  · intro j
    rw [mul_assoc]
    exact ht' j
  · intro N hN
    have hn : 1 ≤ (N : ℝ)^D := one_le_pow₀ (by exact_mod_cast (show 1 ≤ N from hN))
    choose n h h' using fun j =>
      prefix_dyadic_volume hd (one_le_mul_of_one_le_of_one_le hn ((hs j).trans (hh j)))
    exact ⟨n,fun j => ⟨prefix_scaled_width hd hc (hs j) (hh j) (ht' j) (h j),h j,h' j⟩⟩

end SarnakK.OrdinaryLaw
