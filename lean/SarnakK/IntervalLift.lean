module

public import SarnakK.BoxEmbedding

/-!
# Exact interval normalization for the box inverse argument

Embed the interval and the original box in the same cyclic group.
The two zero extensions agree pointwise. Consequently their cube
numerators coincide, including repeated vertices and signed steps.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped Classical BigOperators

variable {G : Type} [AddCommGroup G] {B : Finset G} {ρ : G →+ ℤ}

private theorem weighted_cube_sum (A : Finset G) {s : ℕ} (hs : 0 < s) (g : G → ℝ) :
    ((cubesIn A s).card : ℝ) * boxUniformity A s g ^ (2^s : ℕ) =
      ∑ p ∈ cubesIn A s, ∏ ω : Finset (Fin s), g (cubeVertex A s p ω) := by
  rw [boxUniformity_pow A hs]
  by_cases he : cubesIn A s = ∅
  · simp [he]
  have hp : 0 < (cubesIn A s).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  field_simp

theorem interval_normalization (hB : PreservesDiff B ρ) {N : ℕ} (hN : 0 < N)
    (hρ : ∀ x ∈ B, ρ x ∈ Finset.Ico (0 : ℤ) (N : ℤ))
    (s : ℕ) (hs : 0 < s) (f : G → ℝ) :
    ((cubesIn (Finset.Ico (0 : ℤ) (N : ℤ)) s).card : ℝ) *
      boxUniformity (Finset.Ico (0 : ℤ) (N : ℤ)) s
        (fun t => (extendZero B ρ (fun x => (f x : ℂ)) t).re) ^ (2^s : ℕ) =
      ((cubesIn B s).card : ℝ) * boxUniformity B s f ^ (2^s : ℕ) := by
  let I := Finset.Ico (0 : ℤ) (N : ℤ)
  let : NeZero (2 * N) := ⟨by positivity⟩
  let σ := (Int.castRingHom (ZMod (2*N))).toAddMonoidHom
  have hI : PreservesDiff I σ := by
    intro x hx y hy z hz w hw he
    simp only [I, Finset.mem_Ico] at hx hy hz hw
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x-y) (z-w) (2*N)).mp he
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))).symm
  have hc : PreservesDiff B (σ.comp ρ) := by
    intro x hx y hy z hz w hw he
    apply hB x hx y hy z hz w hw
    simp only [AddMonoidHom.comp_apply, map_sub ρ] at he
    rw [map_sub, map_sub]
    exact hI _ (hρ x hx) _ (hρ y hy) _ (hρ z hz) _ (hρ w hw) he
  let g (y : ℤ) := (extendZero B ρ (fun x => (f x : ℂ)) y).re
  have hext : extendZero I σ (fun y => (g y : ℂ)) =
      extendZero B (σ.comp ρ) (fun x => (f x : ℂ)) := by
    funext t
    by_cases ht : ∃ x ∈ B, (σ.comp ρ) x = t
    · obtain ⟨x,hx,rfl⟩ := ht
      rw [extendZero_apply hc _ hx, AddMonoidHom.comp_apply,
        extendZero_apply hI _ (hρ x hx)]
      unfold g
      rw [extendZero_apply hB _ hx, Complex.ofReal_re]
    rw [show extendZero B (σ.comp ρ) (fun x => (f x : ℂ)) t = 0 from
      by rw [extendZero, dite_eq_right ht]]
    by_cases hu : ∃ y ∈ I, σ y = t
    · obtain ⟨y,hy,rfl⟩ := hu
      have hn : ¬ ∃ x ∈ B, ρ x = y := by
        rintro ⟨x,hx,rfl⟩
        exact ht ⟨x,hx,rfl⟩
      rw [extendZero_apply hI _ hy]
      simp [g, extendZero, hn]
    · rw [extendZero, dite_eq_right hu]
  rw [weighted_cube_sum _ hs, weighted_cube_sum _ hs, ← extendZero_cube_sum hI s g,
    ← extendZero_cube_sum hc s f, hext]

end SarnakK
