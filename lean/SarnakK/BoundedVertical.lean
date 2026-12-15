module

public import SarnakK.BoxReplacement

/-!
# Keeping the bounded vertical weight as a form

At order at least the number of words we may spend one differencing
step on the vertical weight itself. This avoids any Fourier approximation
of the bounded model, including its cutoff. The bound on the model may
depend on the sieve level and is paid only on the word term.
-/

@[expose] public section
namespace SarnakK
open scoped BigOperators Classical

variable {G R ι : Type} [AddCommGroup G] [CommRing R] [Fintype R]

theorem bounded_vertical_word {B : Finset G} {ρ : G →+ R} (hB : PreservesDiff B ρ)
    (t : Finset ι) (j : ι) (hj : j ∈ t)
    (a : ι → R) (ha : ∀ i ∈ t.erase j, IsUnit (a j - a i))
    (w : ι → R → ℂ) (hw : ∀ i ∈ t, ∀ x, ‖w i x‖ ≤ 1)
    (M : R → ℂ) {C : ℝ} (hC : 0 < C) (hM : ∀ x, ‖M x‖ ≤ C)
    (n : ℕ) (hn : t.card ≤ n+2) (f : G → ℝ) (ξ : G → ℂ)
    (hξ : ∀ x y, ξ (x+y) = ξ x * ξ y) (huξ : ∀ x, ‖ξ x‖ = 1)
    (hword : w j = extendZero B ρ (fun x => ξ x * (f x : ℂ))) :
    ‖residueMean t a w M‖ ≤ C * boxUniformity B (n+2) f := by
  let φ (i : ι) := if i = j then verticalHom R else slopeHom (a i)
  let v (i : ι) (x : R) := if i = j then M x / (C : ℂ) else w i x
  have hv (i : ι) (hi : i ∈ t) (x : R) : ‖v i x‖ ≤ 1 := by
    by_cases hij : i = j
    · simp only [v, ite_eq_left hij, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hC]
      exact (div_le_one hC).mpr (hM x)
    · simpa only [v, ite_eq_right hij] using hw i hi x
  have ht (i : ι) (hi : i ∈ t) : ∃ d : R →+ R × R,
      (∀ h, slopeHom (a j) (d h) = h) ∧ (∀ h, φ i (d h) = 0) := by
    by_cases hij : i = j
    · rw [show φ i = verticalHom R by simp [φ, hij]]
      refine ⟨(AddMonoidHom.id R).prod (0 : R →+ R), ?_, fun _ => rfl⟩
      intro h
      change h + a j * 0 = h
      simp
    · rw [show φ i = slopeHom (a i) by simp [φ, hij]]
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.mp (ha i (Finset.mem_erase.mpr ⟨hij, hi⟩))
      refine ⟨shiftDirection (a i) u, ?_, shiftDirection_zero (a i) u⟩
      intro h
      change -(a i * (u * h)) + a j * (u * h) = h
      calc
        _ = (u * (a j - a i)) * h := by ring
        _ = h := by rw [hu, one_mul]
  let F (z : R × R) := w j (slopeHom (a j) z) * ∏ i ∈ t, v i (φ i z)
  have hmean : residueMean t a w M = (C : ℂ) * 𝔼 z, F z := by
    rw [residueMean, Finset.mul_expect]
    refine Finset.expect_congr rfl fun z _ => ?_
    have he : (∏ i ∈ t.erase j, v i (φ i z)) =
        ∏ i ∈ t.erase j, w i (slopeForm (a i) z) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij := (Finset.mem_erase.mp hi).1
      simp [v, φ, hij, slopeHom]
    unfold F
    rw [← Finset.mul_prod_erase t (fun i => v i (φ i z)) hj, he,
      ← Finset.mul_prod_erase t (fun i => w i (slopeForm (a i) z)) hj]
    have hjv : v j (φ j z) = M z.2 / (C : ℂ) := by simp [v, φ, verticalHom]
    rw [hjv]
    have hc : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
    rw [mul_left_comm (C : ℂ), ← mul_assoc (C : ℂ), mul_div_cancel₀ _ hc,
      mul_left_comm (M z.2), show slopeHom (a j) z = slopeForm (a j) z from rfl]
  have hp := Finset.card_pos.mpr (show t.Nonempty from ⟨j, hj⟩)
  have hpow : ‖𝔼 z, F z‖ ^ (2 ^ (n+2)) ≤ gowersPower (n+1) (w j) := by
    refine le_gowersPower_of_le (norm_nonneg _) (m := t.card - 1) (by omega) ?_
    rw [Nat.sub_add_cancel hp]
    exact generalized_von_neumann t ⟨j, hj⟩ (slopeHom (a j)) φ ht (w j) v hv
  rw [hword] at hpow
  have hbox := phased_box_bound hB (n+2) (by omega) f ξ hξ huξ
  rw [show n+2-1 = n+1 by omega] at hbox
  rw [hmean, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  by_contra! hlt
  exact (pow_lt_pow_left₀ hlt (boxUniformity_nonneg _ (by omega) _)
    (by positivity : (2 : ℕ) ^ (n+2) ≠ 0)).not_ge (hpow.trans hbox)

end SarnakK
