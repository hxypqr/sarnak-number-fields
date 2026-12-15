module

public import SarnakK.IdealErase

/-!
# Deleting the marks in the final prime average

The complex array may depend on the prime as well as the horizontal
start. Only the dictionary is fixed before the common residue is chosen.
The selected array may depend on that residue.
-/

@[expose] public section
namespace SarnakK
open Filter Topology
open scoped NumberField BigOperators Classical

theorem prime_expect_eq {G : Type} (T B : Finset G) (u : G → ℂ) (F : G → G → ℂ) :
    (𝔼 p : ↥T, 𝔼 x : ↥B, u p.val * F p.val x.val) =
      (𝔼 p ∈ T, u p * 𝔼 x ∈ B, F p x) := by
  have he (S : Finset G) (g : G → ℂ) : (𝔼 x ∈ S, g x) = 𝔼 x : ↥S, g x.val := by
    rw [Finset.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      Finset.sum_coe_sort S g, Fintype.card_coe]
  rw [he T]
  refine Finset.expect_congr rfl fun p _ => ?_
  rw [he B, Finset.mul_expect]

variable {K : Type} [Field K] [NumberField K]

theorem marked_average_limit (e : Coordinates K) {α : Type} {l : Filter α}
    {I J : α → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    {P : α → ℕ} (p : ∀ n, I n → Ideal (𝓞 K)) [∀ n i, Fintype (𝓞 K ⧸ p n i)]
    [∀ n, Fintype (𝓞 K ⧸ (⨅ i, p n i))]
    (A : ∀ n, J n → I n → ↥(cube e (P n)) → ℂ) {L : ℝ} (hL : 0 < L)
    (hP : Tendsto P l atTop)
    (hnorm : ∀ᶠ n in l, ∀ i, p n i ≠ ⊥ ∧
      (Ideal.absNorm (p n i) : ℝ) ≤ L * (P n : ℝ) ^ Module.finrank ℚ K)
    (hcop : ∀ᶠ n in l, Pairwise (fun i j => IsCoprime (p n i) (p n j)))
    (hA : ∀ᶠ n in l, ∀ j i x, ‖A n j i x‖ ≤ 1)
    (hM : Tendsto (fun n => Fintype.card (I n)) l atTop)
    (hJ : Tendsto (fun n => Real.log (Fintype.card (J n)) / Fintype.card (I n)) l (𝓝 0))
    (pick : ∀ n, (𝓞 K ⧸ (⨅ i, p n i)) → J n)
    (hraw : Tendsto (fun n => 𝔼 z, ‖𝔼 i, 𝔼 x, A n (pick n z) i x‖) l (𝓝 0)) :
    Tendsto (fun n => 𝔼 z : 𝓞 K ⧸ (⨅ i, p n i),
      ‖𝔼 i : I n, 𝔼 x : ↥(cube e (P n)),
        ((if Quotient.out z + x.val ∈ p n i then (Ideal.absNorm (p n i) : ℝ) else 0 : ℝ) : ℂ) *
          A n (pick n z) i x‖) l (𝓝 0) := by
  have h := (ideal_erase_period e p A hL hP hnorm hcop hA hM hJ).add hraw
  simp only [zero_add, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul,
    Finset.expect_sub_distrib] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => Finset.expect_nonneg fun _ _ => norm_nonneg _) ?_
  refine Eventually.of_forall fun n => ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ => ?_
  have htri (u v : ℂ) : ‖u‖ ≤ ‖u-v‖ + ‖v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (u-v) v
  refine (htri _ _).trans (add_le_add ?_ le_rfl)
  exact le_ciSup (f := fun j : J n =>
    ‖(𝔼 i : I n, 𝔼 x : ↥(cube e (P n)),
      ((if Quotient.out z + x.val ∈ p n i then (Ideal.absNorm (p n i) : ℝ) else 0 : ℝ) : ℂ) *
        A n j i x) - (𝔼 i, 𝔼 x, A n j i x)‖) (Set.finite_range _).bddAbove (pick n z)

end SarnakK
