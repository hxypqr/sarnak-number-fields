module

public import SarnakK.OuterBox
public import SarnakK.CubeCount

/-!
# A common bounded cover for every moving box

An offset of size comparable with X may reach an inner face of the
archimedean annulus. In integral coordinates the sum lies in a fixed
ball scaled by the larger of the two lengths. When the offset box is
shorter, sum over centres first. Otherwise sum over offsets first.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Metric
open scoped NumberField BigOperators Classical

variable {K : Type} [Field K] [NumberField K]

theorem enlarged_cover (e : Coordinates K) (L : ℝ) (hL : 1 < L) :
    ∃ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω ∧
      ∀ᶠ X : ℝ in atTop, ∀ R : ℝ, X ≤ R → ∀ H : ℕ, (H : ℝ) ≤ R →
        ∀ n ∈ annulus K L X, ∀ t ∈ cube e H, n + t ∈ region e Ω R := by
  obtain ⟨S,hS,_,hs⟩ := annulus_cover e L hL
  obtain ⟨M,hM,hb⟩ := hS.exists_pos_norm_le
  let Ω := closedBall (0 : Fin (Module.finrank ℚ K) → ℝ) (M+1)
  have hΩ : Bornology.IsBounded Ω := isBounded_closedBall
  refine ⟨Ω,hΩ,?_⟩
  filter_upwards [hs, eventually_gt_atTop (0 : ℝ)] with X hsub hX
  intro R hXR H hHR n hn t ht
  have hR := hX.trans_le hXR
  have hn' := hb _ ((mem_region e S hS hX n).mp (hsub hn))
  apply (mem_region e Ω hΩ hR _).mpr
  unfold Ω
  rw [mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [map_add, Pi.add_apply, Int.cast_add, add_div]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hj : ‖(e n j : ℝ) / X‖ ≤ M :=
      (norm_le_pi_norm (fun k => (e n k : ℝ) / X) j).trans hn'
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hX, div_le_iff₀ hX] at hj
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    exact hj.trans (mul_le_mul_of_nonneg_left hXR hM.le)
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_iff₀ hR, one_mul]
    have hj := (mem_cube_coords e H t).mp ht j
    have ha : |e t j| ≤ (H : ℤ) := by rw [abs_of_nonneg hj.1]; exact hj.2.le
    exact (show |(e t j : ℝ)| ≤ (H : ℝ) by exact_mod_cast ha).trans hHR

theorem moving_cover (e : Coordinates K) (L : ℝ) (hL : 1 < L) :
    ∃ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω ∧
      ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, 0 < H → (H : ℝ) ≤ X →
      ∀ f : 𝓞 K → ℝ, (∀ n, 0 ≤ f n) →
        (∑ n ∈ annulus K L X, 𝔼 t ∈ cube e H, f (n+t)) ≤ ∑ n ∈ region e Ω X, f n := by
  obtain ⟨Ω,hΩ,hs⟩ := enlarged_cover e L hL
  refine ⟨Ω,hΩ,?_⟩
  filter_upwards [hs] with X hsub
  intro H hH hHX f hf
  have hne : (cube e H).Nonempty := Finset.card_pos.mp (by rw [card_cube]; positivity)
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le hne fun t ht => ?_
  have hinj : Function.Injective (fun n : 𝓞 K => n + t) := fun _ _ h => add_right_cancel h
  have hs' : (annulus K L X).image (fun n => n + t) ⊆ region e Ω X := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    exact hsub X le_rfl H hHX n hn t ht
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs' (fun n _ _ => hf n))
  exact (Finset.sum_image (f := f) hinj.injOn).symm.le

theorem long_cover (e : Coordinates K) (L : ℝ) (hL : 1 < L) :
    ∃ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω ∧
      ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, X ≤ (H : ℝ) → ∀ n ∈ annulus K L X,
      ∀ f : 𝓞 K → ℝ, (∀ x, 0 ≤ f x) →
        (𝔼 t ∈ cube e H, f (n+t)) ≤
          (∑ x ∈ region e Ω (H : ℝ), f x) / (H : ℝ)^Module.finrank ℚ K := by
  obtain ⟨Ω,hΩ,hs⟩ := enlarged_cover e L hL
  refine ⟨Ω,hΩ,?_⟩
  filter_upwards [hs] with X hsub
  intro H hXH n hn f hf
  rw [Finset.expect_eq_sum_div_card, card_cube, Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hinj : Function.Injective (fun t : 𝓞 K => n + t) := fun _ _ h => add_left_cancel h
  have hs' : (cube e H).image (fun t => n + t) ⊆ region e Ω (H : ℝ) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact hsub _ hXH H le_rfl n hn t ht
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs' (fun n _ _ => hf n))
  exact (Finset.sum_image (f := f) hinj.injOn).symm.le

end SarnakK
