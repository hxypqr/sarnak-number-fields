module

public import SarnakK.Residue

/-!
# Linear phases and the character on the prime variable

The character on the second variable splits over two distinct slopes.
Increasing the order before discarding the twist covers two-point systems,
where the first estimate only yields the absolute mean.
-/

@[expose] public section
noncomputable section
namespace SarnakK

open scoped BigOperators Classical ComplexConjugate

section Group
variable {G : Type} [AddCommGroup G] [Fintype G]

private lemma unit_mul_conj {a : ℂ} (ha : ‖a‖ = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
  simp

theorem gowersPower_unit_mul (n : ℕ) (f : G → ℂ) {a : ℂ} (ha : ‖a‖ = 1) :
    gowersPower n (fun x => a * f x) = gowersPower n f := by
  cases n with
  | zero => simp only [gowersPower, ← Finset.mul_expect, norm_mul, ha, one_mul]
  | succ n =>
    rw [gowersPower, gowersPower]
    refine Finset.expect_congr rfl fun h _ => congrArg (gowersPower n) ?_
    funext x
    simp only [multiplicativeDiff, map_mul]
    calc
      _ = (a * conj a) * (f (x+h) * conj (f x)) := by ring
      _ = _ := by rw [unit_mul_conj ha, one_mul]

/-- For a zero extension it suffices to have constant phase differences
on pairs belonging to the support. -/
theorem gowersPower_phase (n : ℕ) (f χ : G → ℂ)
    (hχ : ∀ h, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, f (x+h) ≠ 0 → f x ≠ 0 →
      χ (x+h) * conj (χ x) = c) :
    gowersPower (n+1) (fun x => χ x * f x) = gowersPower (n+1) f := by
  rw [gowersPower, gowersPower]
  refine Finset.expect_congr rfl fun h _ => ?_
  obtain ⟨c,hc,hc'⟩ := hχ h
  rw [← gowersPower_unit_mul n (multiplicativeDiff f h) hc]
  refine congrArg (gowersPower n) ?_
  funext x
  by_cases h₁ : f (x+h) = 0
  · simp [multiplicativeDiff, h₁]
  by_cases h₂ : f x = 0
  · simp [multiplicativeDiff, h₂]
  simp only [multiplicativeDiff, map_mul, ← hc' x h₁ h₂]
  ring

theorem gowersPower_twist (n : ℕ) (f χ : G → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y)
    (hu : ∀ x, ‖χ x‖ = 1) :
    gowersPower (n+1) (fun x => χ x * f x) = gowersPower (n+1) f := by
  refine gowersPower_phase n f χ (fun h => ⟨χ h, hu h, ?_⟩)
  intro x _ _
  rw [hχ, mul_comm (χ x), mul_assoc, unit_mul_conj (hu x), mul_one]

end Group

theorem twisted_slope_von_neumann {R ι : Type} [CommRing R] [Fintype R]
    (s : Finset ι) (hs : s.Nonempty) (b : R) (a : ι → R)
    (ha : ∀ i ∈ s, IsUnit (b - a i)) (χ : R → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y)
    (hu : ∀ x, ‖χ x‖ = 1) (f : R → ℂ) (w : ι → R → ℂ)
    (hw : ∀ i ∈ s, ∀ x, ‖w i x‖ ≤ 1) (n : ℕ) (hn : s.card ≤ n + 2) :
    ‖𝔼 z : R × R, χ z.2 * f (slopeForm b z) * ∏ i ∈ s, w i (slopeForm (a i) z)‖ ^
      (2 ^ (n + 2)) ≤ gowersPower (n + 1) f := by
  obtain ⟨j,hj⟩ := hs
  obtain ⟨u,hu'⟩ := isUnit_iff_exists_inv'.mp (ha j hj)
  let ψ (x : R) := χ (u*x)
  let F (x : R) := ψ x * f x
  let W (i : ι) (x : R) := (if i = j then χ (-(u*x)) else 1) * w i x
  have hW (i : ι) (hi : i ∈ s) (x : R) : ‖W i x‖ ≤ 1 := by
    by_cases hij : i = j <;> simpa [W, hij, hu] using hw i hi x
  have hfac (z : R × R) :
      χ z.2 = ψ (slopeForm b z) * χ (-(u * slopeForm (a j) z)) := by
    unfold ψ
    rw [← hχ]
    congr 1
    calc
      _ = (u * (b - a j)) * z.2 := by rw [hu', one_mul]
      _ = _ := by unfold slopeForm; ring
  have he (z : R × R) : χ z.2 * f (slopeForm b z) * ∏ i ∈ s, w i (slopeForm (a i) z) =
      F (slopeForm b z) * ∏ i ∈ s, W i (slopeForm (a i) z) := by
    simp only [W, F, Finset.prod_mul_distrib, hfac z]
    rw [Finset.prod_ite_eq_of_mem' s j (fun i => χ (-(u * slopeForm (a i) z))) hj]
    ring
  have hψ (x y : R) : ψ (x+y) = ψ x * ψ y := by unfold ψ; rw [mul_add, hχ]
  have hpos := Finset.card_pos.mpr (show s.Nonempty from ⟨j,hj⟩)
  simp only [he]
  rw [← gowersPower_twist n f ψ hψ (fun x => hu (u*x))]
  refine le_gowersPower_of_le (f := F) (norm_nonneg _) (m := s.card - 1) (by omega) ?_
  rw [Nat.sub_add_cancel hpos]
  exact slope_von_neumann s ⟨j,hj⟩ b a ha F W hW

end SarnakK
