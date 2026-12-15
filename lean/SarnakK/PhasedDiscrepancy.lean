module

public import SarnakK.BoxReplacement

/-!
# Prime replacement with an archimedean amplitude

Each phase only needs to be a character of the lattice. The residual
error is charged in normalized L¹ before using the vertical Gowers bound.
-/

@[expose] public section
namespace SarnakK
open scoped BigOperators Classical

variable {G R ι J : Type} [AddCommGroup G] [CommRing R] [Fintype R]
variable {A : Finset G} {ρ : G →+ R}

theorem phased_discrepancy (hA : PreservesDiff A ρ)
    (t : Finset ι) (ht : 2 ≤ t.card) (a : ι → R)
    (w : ι → R → ℂ) (hw : ∀ i ∈ t, ∀ x, ‖w i x‖ ≤ 1)
    (P M : R → ℂ) (T : Finset J) (c : J → ℂ) (g : G → ℝ) (ψ : J → G → ℂ)
    (hψ : ∀ l ∈ T, ∀ x y, ψ l (x+y) = ψ l x * ψ l y)
    (hu : ∀ l ∈ T, ∀ x, ‖ψ l x‖ = 1) :
    ‖residueMean t a w P - residueMean t a w M‖ ≤
      (𝔼 x, ‖(P x - M x) - ∑ l ∈ T, c l * extendZero A ρ (fun u => ψ l u * (g u : ℂ)) x‖) +
        (∑ l ∈ T, ‖c l‖) * boxUniformity A t.card g := by
  let χ (l : J) := extendZero A ρ (fun u => ψ l u * (g u : ℂ))
  let F (x : R) := ∑ l ∈ T, c l * χ l x
  let D (x : R) := P x - M x
  have hne : t.Nonempty := Finset.card_pos.mp (by omega)
  have hc (l : J) (hl : l ∈ T) : ‖residueMean t a w (χ l)‖ ≤ boxUniformity A t.card g := by
    by_contra! h
    exact (pow_lt_pow_left₀ h (boxUniformity_nonneg _ (by omega) _)
      (by positivity : (2 : ℕ) ^ t.card ≠ 0)).not_ge
        ((vertical_von_neumann t hne a (χ l) w hw).trans
          (phased_box_bound hA t.card ht g (ψ l) (hψ l hl) (hu l hl)))
  have hF : ‖residueMean t a w F‖ ≤ (∑ l ∈ T, ‖c l‖) * boxUniformity A t.card g := by
    unfold F
    rw [residueMean_fourier, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hc l hl) (norm_nonneg _)
  have hE : ‖residueMean t a w D - residueMean t a w F‖ ≤ 𝔼 x, ‖D x - F x‖ := by
    rw [residueMean_sub]
    exact residueMean_l1 t a w hw _
  have h := norm_add_le (residueMean t a w D - residueMean t a w F) (residueMean t a w F)
  rw [sub_add_cancel] at h
  rw [residueMean_sub]
  exact h.trans (add_le_add hE hF)

/-- The approximation error only sees the first absolute moment of the
discrepancy. In particular, there is no sup-norm loss from prime weights. -/
theorem phase_amplitude_error (hA : PreservesDiff A ρ)
    (P M : R → ℂ) (T : Finset J) (c : J → ℂ) (g : G → ℝ) (ψ : J → G → ℂ)
    (b : G → ℂ) {ε : ℝ}
    (hD : ∀ x, P x - M x = extendZero A ρ (fun u => b u * (g u : ℂ)) x)
    (hb : ∀ u ∈ A, ‖b u - ∑ l ∈ T, c l * ψ l u‖ ≤ ε) :
    (𝔼 x, ‖(P x - M x) - ∑ l ∈ T, c l * extendZero A ρ (fun u => ψ l u * (g u : ℂ)) x‖) ≤
      ε * ((∑ u ∈ A, |g u|) / (Fintype.card R : ℝ)) := by
  let E (x : R) :=
    ‖(P x - M x) - ∑ l ∈ T, c l * extendZero A ρ (fun u => ψ l u * (g u : ℂ)) x‖
  have he : (∑ x : R, E x) = ∑ x ∈ A.image ρ, E x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
    have h : ¬∃ u ∈ A, ρ u = x := fun h' => hx (Finset.mem_image.mpr h')
    simp [E, hD, extendZero, h]
  change (𝔼 x, E x) ≤ _
  rw [Fintype.expect_eq_sum_div_card, he, Finset.sum_image hA.injOn, ← mul_div_assoc,
    Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u hu => ?_) (by positivity)
  have hs : (∑ l ∈ T, c l * extendZero A ρ (fun v => ψ l v * (g v : ℂ)) (ρ u)) =
      (∑ l ∈ T, c l * ψ l u) * (g u : ℂ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [extendZero_apply hA _ hu, mul_assoc]
  unfold E
  rw [hD, extendZero_apply hA _ hu, hs, ← sub_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb u hu) (abs_nonneg _)

end SarnakK
