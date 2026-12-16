module

public import SarnakK.HeckeBridgeRegular

/-!
# Smooth and rational substitutions preserve regular observables
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

variable [PseudoMetricSpace G] [PseudoMetricSpace H]
    {Γ : Subgroup G} {Λ : Subgroup H} {e : Coordinates K} {N u v L q : ℕ}
    {F : ↥(cube e N) → G ⧸ Γ → ℝ}

variable {ι : H →* G} {E R : 𝓞 K → G}

/-- Smooth outer factor on the full cube and the subgroup embedding.
The Lipschitz estimate is independent of the rational right factor. -/
structure SmoothLeft (e : Coordinates K) (N L : ℕ) (E : 𝓞 K → G) (ι : H →* G) : Prop where
  increments : ∀ a b : ↥(cube e N),
    dist (E a.val) (E b.val) ≤ L * ‖pt e N a.val - pt e N b.val‖
  translate : ∀ b : ↥(cube e N), ∀ x y : G, dist (E b.val*x) (E b.val*y) ≤ L * dist x y
  embedding : ∀ x y, dist (ι x) (ι y) ≤ L * dist x y

variable [IsIsometricSMul Gᵐᵒᵖ G]

theorem SmoothLeft.joint (h : SmoothLeft e N L E ι) (a b : ↥(cube e N)) (x y : H) (z : G) :
    dist (E a.val * ι x * z) (E b.val * ι y * z) ≤
      L * ‖pt e N a.val - pt e N b.val‖ + (L:ℝ)^2 * dist x y := by
  rw [dist_mul_right]
  refine (dist_triangle _ (E b.val * ι x) _).trans (add_le_add ?_ ?_)
  · rw [dist_mul_right]
    exact h.increments _ _
  rw [sq,mul_assoc]
  exact (h.translate _ _ _).trans
    (mul_le_mul_of_nonneg_left (h.embedding _ _) (Nat.cast_nonneg _))


theorem refine_period {a b : 𝓞 K} {q r : ℕ} (hd : q ∣ r)
    (he : reduceMod K r a = reduceMod K r b) : reduceMod K q a = reduceMod K q b := by
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
    ((Nat.cast_dvd_cast (α := 𝓞 K) hd).trans
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he))))

def testCost (u L q : ℕ) := u*q + u*(1+L+L^2)

/-- The new period only needs to refine the old one and the period of
the right translates. No additional cutting planes are needed. -/
theorem Regular.substitution (h : Regular e N u Γ F) (hs : SmoothLeft e N L E ι)
    (hΓ : ∀ n, Compatible ι Λ Γ (R n)) (hq : 0 < q) (hr : PeriodicCosets Γ q R) :
    Regular e N (testCost u L q) Λ
      (fun a x => F a (substitute (E a.val) (R a.val) (hΓ a.val) x)) := by
  obtain ⟨h,r,h₁,h₂,k,hk,B,hB⟩ := h
  have hu : u*q ≤ testCost u L q := Nat.le_add_right _ _
  refine ⟨fun a _ => h a _,r*q,Nat.mul_pos h₁ hq,(Nat.mul_le_mul_right _ h₂).trans hu,
    k,hk.trans ((Nat.le_mul_of_pos_right _ hq).trans hu),B,?_⟩
  intro a b he hb x y
  have hp := hr _ _ (refine_period (dvd_mul_left _ _) he)
  have h₃ : ((E b.val * ι y * R b.val : G) : G ⧸ Γ) =
      ((E b.val * ι y * R a.val : G) : G ⧸ Γ) :=
    QuotientGroup.mk_mul_left_cancel_iff.mpr hp.symm
  simp only [substitute_mk,h₃]
  refine (hB _ _ (refine_period (dvd_mul_right _ _) he) hb _ _).trans ?_
  have ha := hs.joint a b x y (R a.val)
  have hi : (u:ℝ)*(1+L+L^2) ≤ testCost u L q := by
    exact_mod_cast (show u*(1+L+L^2) ≤ testCost u L q from Nat.le_add_left _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (by positivity))
  refine (mul_le_mul_of_nonneg_left (add_le_add_right ha _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  nlinarith only [mul_nonneg (sq_nonneg (L:ℝ))
    (norm_nonneg (pt e N a.val - pt e N b.val)), mul_nonneg
      (by positivity : 0 ≤ 1+(L:ℝ)) (dist_nonneg (x := x) (y := y))]

end Lifting
end SarnakK.PrimeTransfer.MarkWave
