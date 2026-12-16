module

public import SarnakK.SeedTail

/-!
# Variance of the unforced small-prime count

The tilted estimate is split into an upper tail under the original
law and a lower tail after forcing a fixed list of primes. The second
estimate only needs the one- and two-point marginals.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset
open scoped Classical BigOperators

variable {α X : Type} [Fintype X] [Nonempty X]
    {S : Finset α} {w : α → ℝ} {H : X → Finset α}

def hit (H : X → Finset α) (i : α) (x : X) : ℝ := if i ∈ H x then 1 else 0

omit [Nonempty X] in
theorem HitLaw.one (h : HitLaw S w H) {i : α} (hi : i ∈ S) : (𝔼 x, hit H i x) = w i := by
  simpa [hit] using h.2 {i} (singleton_subset_iff.mpr hi)

omit [Nonempty X] in
theorem HitLaw.two (h : HitLaw S w H) {i j : α} (hi : i ∈ S) (hj : j ∈ S)
    (hne : i ≠ j) : (𝔼 x, hit H i x * hit H j x) = w i * w j := by
  have hm : ({i,j} : Finset α) ⊆ S := insert_subset hi (singleton_subset_iff.mpr hj)
  have hp := h.2 _ hm
  rw [prod_insert (by simp [hne]),prod_singleton] at hp
  refine Eq.trans (expect_congr rfl fun x _ => ?_) hp
  by_cases h₁ : i ∈ H x <;> simp [hit,insert_subset_iff,h₁]

theorem HitLaw.covariance (h : HitLaw S w H) {i j : α} (hi : i ∈ S) (hj : j ∈ S) :
    (𝔼 x, (hit H i x - w i) * (hit H j x - w j)) ≤ if j = i then w i else 0 := by
  simp only [sub_mul,mul_sub,expect_sub_distrib,← expect_mul,← mul_expect,
    Fintype.expect_const,h.one hi,h.one hj]
  by_cases he : j = i
  · subst j
    have heq (x : X) : hit H i x * hit H i x = hit H i x := by unfold hit; split <;> simp
    simp_rw [heq]
    rw [h.one hi,ite_eq_left trivial]
    nlinarith [sq_nonneg (w i)]
  · rw [h.two hi hj (Ne.symm he),ite_eq_right he]
    exact le_of_eq (by ring)

theorem HitLaw.variance (h : HitLaw S w H) :
    (𝔼 x, (((H x).card : ℝ) - (∑ i ∈ S, w i))^2) ≤ ∑ i ∈ S, w i := by
  have hx (x : X) : ((H x).card : ℝ) - (∑ i ∈ S, w i) =
      ∑ i ∈ S, (hit H i x - w i) := by
    rw [sum_sub_distrib]
    simp only [hit,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h.1 x),
      sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hx,sq,sum_mul,mul_sum]
  rw [expect_sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [expect_sum_comm]
  exact (sum_le_sum (fun j hj => h.covariance hi hj)).trans_eq (by simp [hi])

theorem HitLaw.chebyshev (h : HitLaw S w H) {t : ℝ} (ht : 0 < t) :
    (𝔼 x, if t ≤ |((H x).card : ℝ) - (∑ i ∈ S, w i)| then (1:ℝ) else 0) ≤
      (∑ i ∈ S, w i) / t^2 := by
  rw [le_div_iff₀ (by positivity : 0 < t^2),expect_mul]
  refine le_trans (expect_le_expect ?_) h.variance
  intro x _
  split
  · rename_i hx
    simpa only [one_mul,sq_abs] using pow_le_pow_left₀ ht.le hx 2
  · rw [zero_mul]
    exact sq_nonneg _

end SarnakK.Seed
