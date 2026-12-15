module

public import SarnakK.PrimeBounds
public import SarnakK.BoxReplacement

/-!
# First moment of the principal von Mangoldt weight

Freeze a single cutoff at which the discrepancy norm is at most one.
Testing against the constant phase bounds its signed mass in the residue
ring. The model contributes at most its fixed supremum times the ring size.
No further asymptotic for the number of prime generators is needed here.
-/

@[expose] public section
namespace SarnakK
open Filter
open scoped NumberField Classical BigOperators

theorem prime_mass_bound {K : Type} [Field K] [NumberField K] (e : Coordinates K)
    (A : ℝ → Finset (𝓞 K)) {m : ℕ} (hm : 2 ≤ m) (hprime : PrimeMixedInput K A m) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ R : ℝ in atTop, ∀ H : ℕ, 0 < H →
      (∀ y ∈ A R, ∀ i, (e y i).natAbs < H) →
      (∑ y ∈ A R, principalMangoldt y) / (H : ℝ) ^ Module.finrank ℚ K ≤ L := by
  obtain ⟨w, hw⟩ := (primeModel_regular K A m hm hprime 1 zero_lt_one).exists
  obtain ⟨C, hC, hc⟩ := primeModel_bounded K w
  refine ⟨(1 + C) * (4 : ℝ) ^ Module.finrank ℚ K, by positivity, ?_⟩
  filter_upwards [hw] with R hR
  intro H hH hbox
  let : Fintype (ModRing K (4 * H)) :=
    @Fintype.ofFinite _ (modRing_finite K (by positivity : 0 < 4 * H))
  have hi : PreservesDiff (A R) (reduceMod K (4 * H)).toAddMonoidHom := by
    refine preservesDiff_of_bound e (A R) (fun _ => -(H : ℤ))
      (H := 2 * H) (q := 4 * H) (by omega) ?_
    intro y hy i
    have := hbox y hy i
    omega
  let N := (Fintype.card (ModRing K (4 * H)) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hcard : ((A R).card : ℝ) ≤ N := by
    have h := Finset.card_le_univ ((A R).image (reduceMod K (4 * H)).toAddMonoidHom)
    rw [Finset.card_image_of_injOn hi.injOn] at h
    unfold N
    exact_mod_cast h
  have hdiff : (∑ y ∈ A R, principalMangoldt y) - (∑ y ∈ A R, primeModel K w y) ≤ N := by
    let g (y : 𝓞 K) := principalMangoldt y - primeModel K w y
    have hu : boxUniformity (A R) m g ≤ 1 := (le_abs_self _).trans hR.le
    have ht := (box_twisted_sum hi m hm g (fun _ => 1) (by simp) (by simp)).trans hu
    simp only [one_mul, ← Complex.ofReal_sum, norm_div, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast] at ht
    rw [← Finset.sum_sub_distrib]
    exact (le_abs_self _).trans ((div_le_one₀ hN).mp ht)
  have hmodel : (∑ y ∈ A R, primeModel K w y) ≤ N * C := by
    calc
      _ ≤ ∑ _y ∈ A R, C := Finset.sum_le_sum fun y _ => (le_abs_self _).trans (hc y)
      _ = ((A R).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * C := mul_le_mul_of_nonneg_right hcard hC.le
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ N + N * C := by linarith only [hdiff, hmodel]
    _ = _ := by
      unfold N
      rw [card_modRing, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
      ring

end SarnakK
