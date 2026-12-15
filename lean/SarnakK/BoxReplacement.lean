module

public import SarnakK.BoxEmbedding
public import SarnakK.Replacement

/-!
# Prime replacement with lattice box Gowers norms

The phase on either lattice box may have arbitrary frequency. Only the
Fourier expansion of the approximating model uses characters of the
residue group itself.
-/

@[expose] public section
namespace SarnakK
open scoped BigOperators Classical

variable {G R ι J : Type} [AddCommGroup G] [CommRing R] [Fintype R]

theorem phased_box_bound {B : Finset G} {ρ : G →+ R} (hB : PreservesDiff B ρ)
    (m : ℕ) (hm : 2 ≤ m) (f : G → ℝ) (ψ : G → ℂ)
    (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y) (hu : ∀ x, ‖ψ x‖ = 1) :
    gowersPower (m-1) (extendZero B ρ (fun x => ψ x * (f x : ℂ))) ≤
      boxUniformity B m f ^ (2 ^ m : ℕ) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n+2 := ⟨m-2, by omega⟩
  rw [show n + 2 - 1 = n+1 by omega, gowersPower_extendZero hB n _ ψ hψ hu]
  exact gowersPower_extendZero_le_boxUniformity hB (n+1) f

/-- The vertical discrepancy g and distinguished word f are real functions
on the lattice, possibly multiplied by different phases. The word is tested
at order r = n+2, and the vertical discrepancy at order k = card s. -/
theorem box_prime_model_bound {A B : Finset G} {ρ : G →+ R}
    (hA : PreservesDiff A ρ) (hB : PreservesDiff B ρ)
    (s : Finset ι) (j : ι) (hj : j ∈ s) (hs : (s.erase j).Nonempty)
    (a : ι → R) (ha : ∀ i ∈ s.erase j, IsUnit (a j - a i))
    (w : ι → R → ℂ) (hw : ∀ i ∈ s, ∀ x, ‖w i x‖ ≤ 1)
    (P M : R → ℂ) (n : ℕ) (hn : (s.erase j).card ≤ n + 2)
    (T : Finset J) (c : J → ℂ) (χ : J → R → ℂ)
    (hχ : ∀ l ∈ T, ∀ x y, χ l (x+y) = χ l x * χ l y)
    (hu : ∀ l ∈ T, ∀ x, ‖χ l x‖ = 1)
    (g f : G → ℝ) (ψ ξ : G → ℂ)
    (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y) (huψ : ∀ x, ‖ψ x‖ = 1)
    (hξ : ∀ x y, ξ (x+y) = ξ x * ξ y) (huξ : ∀ x, ‖ξ x‖ = 1)
    (hP : (fun x => P x - M x) = extendZero A ρ (fun x => ψ x * (g x : ℂ)))
    (hword : w j = extendZero B ρ (fun x => ξ x * (f x : ℂ))) :
    ‖residueMean s a w P‖ ≤ boxUniformity A s.card g +
      (𝔼 x, ‖M x - ∑ l ∈ T, c l * χ l x‖) + (∑ l ∈ T, ‖c l‖) * boxUniformity B (n+2) f := by
  have hk : 2 ≤ s.card := by
    have hp := Finset.card_pos.mpr hs
    rw [Finset.card_erase_of_mem hj] at hp
    omega
  refine prime_model_bound s j hj hs a ha w hw P M n hn T c χ hχ hu
    (boxUniformity_nonneg _ (by omega) _) (boxUniformity_nonneg _ (by omega) _) ?_ le_rfl ?_
  · rw [hP]
    exact phased_box_bound hA s.card hk g ψ hψ huψ
  · rw [hword]
    exact phased_box_bound hB (n+2) (by omega) f ξ hξ huξ

/-- One word, with no prime variable. The denominator is the size of the
ambient group, as in the zero-extension argument. -/
theorem box_twisted_sum {B : Finset G} {ρ : G →+ R} (hB : PreservesDiff B ρ)
    (m : ℕ) (hm : 2 ≤ m) (f : G → ℝ) (ψ : G → ℂ)
    (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y) (hu : ∀ x, ‖ψ x‖ = 1) :
    ‖(∑ x ∈ B, ψ x * (f x : ℂ)) / (Fintype.card R : ℂ)‖ ≤ boxUniformity B m f := by
  let F := extendZero B ρ (fun x => ψ x * (f x : ℂ))
  have h₀ : ‖𝔼 x, F x‖ ^ (2 ^ (0 + 1 : ℕ)) ≤ gowersPower 0 F := by
    simp only [gowersPower, zero_add, pow_one, le_refl]
  have h := le_gowersPower_of_le (norm_nonneg _) (Nat.zero_le (m-1)) h₀
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
  have h' := h.trans (phased_box_bound hB m hm f ψ hψ hu)
  rw [Fintype.expect_eq_sum_div_card] at h'
  unfold F at h'
  rw [extendZero_sum hB] at h'
  by_contra! hlt
  exact (pow_lt_pow_left₀ hlt (boxUniformity_nonneg _ (by omega) _)
    (by positivity : (2 : ℕ) ^ m ≠ 0)).not_ge h'

end SarnakK
