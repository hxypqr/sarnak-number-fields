module

public import SarnakK.PrimeMajorant
public import SarnakK.LatticeLift

/-!
# Prime replacement in the original lattice normalization

The rational modulus, residue words, and zero extensions are all chosen
inside the proof. One power of the ambient volume cancels against the
first moment of the majorant, leaving the cube of the volume ratio.
-/

@[expose] public section
namespace SarnakK
open scoped NumberField Classical BigOperators

private theorem rescale_column {q H c : ℕ} (d : ℕ)
    (hq : 0 < q) (hH : 0 < H) (hc : q ≤ 2 * (c * H)) (S : ℂ) (m E : ℝ)
    (hm : 0 ≤ m) (hE : 0 ≤ E)
    (h : ‖S / ((q : ℂ) ^ d) ^ 2‖ ^ 2 ≤ m / (q : ℝ) ^ d * E) :
    ‖S / ((H : ℂ) ^ d) ^ 2‖ ^ 2 ≤ ((2 * (c : ℝ)) ^ d) ^ 3 * (m / (H : ℝ) ^ d) * E := by
  simp only [norm_div, norm_pow, Complex.norm_natCast] at h ⊢
  have hv : (q : ℝ) ^ d / (H : ℝ) ^ d ≤ (2 * (c : ℝ)) ^ d := by
    rw [← div_pow]
    apply pow_le_pow_left₀ (by positivity) _ d
    rw [div_le_iff₀ (by positivity), mul_assoc]
    exact_mod_cast hc
  calc
    _ = ((q : ℝ) ^ d / (H : ℝ) ^ d) ^ 4 * (‖S‖ / ((q : ℝ) ^ d) ^ 2) ^ 2 := by
      field_simp
    _ ≤ ((q : ℝ) ^ d / (H : ℝ) ^ d) ^ 4 * (m / (q : ℝ) ^ d * E) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((q : ℝ) ^ d / (H : ℝ) ^ d) ^ 3 * (m / (H : ℝ) ^ d) * E := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hv 3) (by positivity)) hE

variable {K ι : Type} [Field K] [NumberField K]

/-- A single loss factor for all bounded words, amplitudes and model levels.
All assumptions on the two weights are local to the vertical window. -/
theorem prime_lattice_majorant (e : Coordinates K) (s : Finset ι) (hs : 2 ≤ s.card)
    (j : ι) (hj : j ∈ s) (a : ι → 𝓞 K) (ha : a j = 0) (hinj : Set.InjOn a ↑s) :
    ∃ L : ℝ, 0 < L ∧ ∀ H : ℕ, 0 < H → ∀ A B : Finset (𝓞 K),
      (∀ y ∈ A, ∀ i, (e y i).natAbs < H) → (∀ x ∈ B, ∀ i, (e x i).natAbs < H) →
      ∀ w : ι → 𝓞 K → ℂ, (∀ k ∈ s, ∀ x, ‖w k x‖ ≤ 1) →
      ∀ (b : 𝓞 K → ℂ) (P M : 𝓞 K → ℝ), (∀ y ∈ A, ‖b y‖ ≤ P y) →
      ∀ C : ℝ, 0 < C → (∀ y ∈ A, |M y| ≤ C) →
      ∀ n : ℕ, s.card ≤ n+2 → ∀ (f : 𝓞 K → ℝ) (ξ : 𝓞 K → ℂ),
      (∀ x y, ξ (x+y) = ξ x * ξ y) → (∀ x, ‖ξ x‖ = 1) →
      w j = (fun x => ξ x * (f x : ℂ)) →
      ‖(∑ y ∈ A, b y * ∑ x ∈ B, ∏ k ∈ s, w k (x + a k * y)) /
          ((H : ℂ) ^ Module.finrank ℚ K) ^ 2‖ ^ 2 ≤
        L * ((∑ y ∈ A, P y) / (H : ℝ) ^ Module.finrank ℚ K) *
          (boxUniformity A s.card (fun y => P y - M y) + C * boxUniformity B (n+2) f) := by
  obtain ⟨c, hc, hq⟩ := prime_lattice_lift e s j hj a ha hinj
  refine ⟨((2 * (c : ℝ)) ^ Module.finrank ℚ K) ^ 3, by positivity, ?_⟩
  intro H hH A B hA hB w hw b P M hb C hC hM n hn f ξ hξ hξ' hwj
  obtain ⟨q, hp, _, hq', hu, hres⟩ := hq H hH
  letI : Fintype (ModRing K q) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
  obtain ⟨hA', hB', hlift⟩ := hres A B hA hB
  obtain ⟨W, hW, hjW, hsum⟩ := hlift w hw
  rw [hwj] at hjW
  let ρ := (reduceMod K q).toAddMonoidHom
  have hAρ : PreservesDiff A ρ := hA'
  let Z (v : 𝓞 K → ℝ) (x : ModRing K q) := (extendZero A ρ (fun y => (v y : ℂ)) x).re
  have hb' (x : ModRing K q) : ‖extendZero A ρ b x‖ ≤ Z P x := by
    by_cases h : ∃ y ∈ A, ρ y = x
    · obtain ⟨y, hy, rfl⟩ := h
      unfold Z
      rw [extendZero_apply hAρ _ hy, extendZero_apply hAρ _ hy, Complex.ofReal_re]
      exact hb y hy
    · simp [Z, extendZero, h]
  have hM' (x : ModRing K q) : |Z M x| ≤ C := by
    by_cases h : ∃ y ∈ A, ρ y = x
    · obtain ⟨y, hy, rfl⟩ := h
      unfold Z
      rw [extendZero_apply hAρ _ hy, Complex.ofReal_re]
      exact hM y hy
    · simpa [Z, extendZero, h] using hC.le
  have hdiff : (fun x => ((Z P x - Z M x : ℝ) : ℂ)) =
      extendZero A ρ (fun y => ((P y - M y : ℝ) : ℂ)) := by
    funext x
    by_cases h : ∃ y ∈ A, ρ y = x <;> simp [Z, extendZero, h]
  have hmass : (𝔼 x, Z P x) = (∑ y ∈ A, P y) / (Fintype.card (ModRing K q) : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    refine congrArg (fun t : ℝ => t / (Fintype.card (ModRing K q) : ℝ)) ?_
    simpa only [Z, Complex.re_sum, Complex.ofReal_re] using
      congrArg Complex.re (extendZero_sum hAρ (fun y => (P y : ℂ)))
  have h := prime_majorant_sq hA' hB' s hs j hj (fun k => reduceMod K q (a k)) hu W hW
    (extendZero A ρ b) (Z P) (Z M) hb' hC hM' (fun y => P y - M y) hdiff n hn f ξ hξ hξ' hjW
  rw [hsum b, hmass, card_modRing, Nat.cast_pow, Nat.cast_pow] at h
  exact rescale_column (Module.finrank ℚ K) hp.pos hH hq' _ _ _
    (Finset.sum_nonneg fun y hy => (norm_nonneg _).trans (hb y hy))
    (add_nonneg (boxUniformity_nonneg _ (by omega) _)
      (mul_nonneg hC.le (boxUniformity_nonneg _ (by omega) _))) h

end SarnakK
