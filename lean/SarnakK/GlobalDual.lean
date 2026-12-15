module

public import SarnakK.DualKernel
public import SarnakK.CubeCount
public import SarnakK.LatticeMean
public import SarnakK.RealPairing

/-!
# A dual witness for the Gowers power on a lattice box

The origin is averaged on the lattice box. All increments are averaged
in the full finite ring. Zero extension and difference preservation
give the exact numerator with no wraparound contribution.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped BigOperators Classical NumberField

variable {G A : Type} [AddCommGroup G] [AddCommGroup A] [Fintype A]
  {B : Finset G} {ρ : G →+ A}

theorem dualCube_origin (hB : PreservesDiff B ρ) (s : ℕ) (f : G → ℝ) :
    let g := fun t => (extendZero B ρ (fun x => (f x : ℂ)) t).re
    (𝔼 x ∈ B, f x * dualCube s g (ρ x)) =
      (∑ p ∈ cubesIn B s, ∏ ω : Finset (Fin s), f (cubeVertex B s p ω)) /
        ((Fintype.card A : ℝ) ^ s * (B.card : ℝ)) := by
  let g := fun t => (extendZero B ρ (fun x => (f x : ℂ)) t).re
  let D (t : A) (h : Fin s → A) :=
    ∏ ω ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅, g (t + ∑ i ∈ ω, h i)
  let M := (Fintype.card A : ℝ) ^ s * (B.card : ℝ)
  change (𝔼 x ∈ B, f x * dualCube s g (ρ x)) = _
  calc
    _ = (∑ x ∈ B, f x * ∑ h : Fin s → A, D (ρ x) h) / M := by
      rw [Finset.expect_eq_sum_div_card]
      simp only [dualCube, Fintype.expect_eq_sum_div_card, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow, ← mul_div_assoc, ← Finset.sum_div, div_div, D, M]
    _ = (∑ t : A, g t * ∑ h : Fin s → A, D t h) / M := by
      exact congrArg (fun u : ℝ => u / M)
        (real_zero_pairing hB f (fun t => ∑ h : Fin s → A, D t h))
    _ = _ := by
      rw [← extendZero_cube_sum hB s f, Fintype.sum_prod_type]
      refine congrArg (fun u : ℝ => u / M) (Finset.sum_congr rfl fun t _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      change g t * D t h = ∏ ω : Finset (Fin s), g (t + ∑ i ∈ ω, h i)
      unfold D
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : Finset (Fin s))),
        Finset.sum_empty, add_zero]

variable {K : Type} [Field K] [NumberField K]

private theorem dual_card_bound (e : Coordinates K) (s : ℕ) {H : ℕ} (hH : 0 < H)
    [Fintype (ModRing K (2*H))] :
    (Fintype.card (ModRing K (2*H)) : ℝ) ^ s * (cube e H).card ≤
      (2 * (s+1) : ℝ) ^ (Module.finrank ℚ K * (s+1)) * (cubesIn (cube e H) s).card := by
  let d := Module.finrank ℚ K
  let N := (cubesIn (cube e H) s).card
  have hc : ((2 * H) ^ d) ^ s * H ^ d ≤ (2 * (s+1)) ^ (d * (s+1)) * N := by
    calc
      _ ≤ ((2*H) ^ d) ^ s * (2*H) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
      _ = 2 ^ (d * (s+1)) * H ^ (d * (s+1)) := by rw [← pow_succ, ← pow_mul, mul_pow]
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact Nat.mul_le_mul_left _ (cubesIn_scale_le e s H hH)
  rw [card_modRing, card_cube]
  exact_mod_cast hc

theorem global_dual (e : Coordinates K) (s : ℕ) (hs : 0 < s) {H : ℕ} (hH : 0 < H)
    [Fintype (ModRing K (2*H))] (f : 𝓞 K → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ g : ModRing K (2*H) → ℝ, (∀ x, |g x| ≤ 1) ∧
      boxUniformity (cube e H) s f ^ (2^s : ℕ) ≤
        (2 * (s+1) : ℝ) ^ (Module.finrank ℚ K * (s+1)) *
        (𝔼 x ∈ cube e H, f x * dualCube s g (reduceMod K (2*H) x)) := by
  let B := cube e H
  let ρ := (reduceMod K (2*H)).toAddMonoidHom
  have hb : PreservesDiff B ρ := preservesDiff_cube e le_rfl
  let g := fun t => (extendZero B ρ (fun x => (f x : ℂ)) t).re
  have hg (t) : |g t| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans
      (extendZero_norm_le (B := B) (ρ := ρ) (fun x => (f x : ℂ)) (fun x _ => ?_) t)
    simpa using hf x
  refine ⟨g,hg,?_⟩
  have hB : 0 < B.card := by rw [show B = cube e H from rfl, card_cube]; positivity
  have hc : 0 < ((cubesIn B s).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (cubesIn_nonempty (Finset.card_pos.mp hB) s)
  have hM : 0 < (Fintype.card (ModRing K (2*H)) : ℝ)^s * B.card := by positivity
  change boxUniformity B s f ^ (2^s : ℕ) ≤ _ * (𝔼 x ∈ B, f x * dualCube s g (ρ x))
  rw [boxUniformity_pow B hs, dualCube_origin hb s f, ← mul_div_assoc, div_le_div_iff₀ hc hM]
  refine (mul_le_mul_of_nonneg_left (dual_card_bound e s hH) (cube_sum_nonneg B hs f)).trans_eq ?_
  rw [← mul_assoc, mul_comm _ ((2 * (s+1) : ℝ) ^ (Module.finrank ℚ K * (s+1)))]

end SarnakK
