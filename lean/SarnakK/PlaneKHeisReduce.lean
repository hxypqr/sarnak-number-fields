module

public import SarnakK.PlaneKHeisLocal

/-!
# Reducing the quadratic coefficients modulo the integer lattice
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Malcev
open scoped Classical BigOperators

variable {r N D C : ℕ} {ρ : ℝ} {f : ℤ → ℝ}

theorem reduce_quadratic (Q : Fin r → Fin r → ℝ) :
    ∃ R : Fin r → Fin r → ℝ, (∀ i j, |R i j| ≤ 1) ∧
      ∀ x L P χ n, liftedQuadratic x L P Q χ n = liftedQuadratic x L P R χ n := by
  let R := fun i j => Int.fract (Q i j)
  refine ⟨R,fun i j => ?_,fun x L P χ n => ?_⟩
  · exact (abs_of_nonneg (Int.fract_nonneg _)).le.trans (Int.fract_lt_one _).le
  refine tsum_congr fun k => ?_
  let m := ∑ i, ∑ j, ⌊Q i j⌋ * k i * k j
  have he : (∑ i, ∑ j, Q i j * k i * k j) =
      (∑ i, ∑ j, R i j * k i * k j) + (m:ℝ) := by
    simp only [m,Int.cast_sum,Int.cast_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [R,Int.fract]
      ring
  rw [he,← add_assoc,Torus.phase_periodic]

theorem affine_linear (α t : Space r) : Heisenberg.AffineSteps (fun n => (n:ℝ) • α + t) := by
  intro n
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_one,
    Int.cast_ofNat]
  ring

theorem quadratic_polynomial (p₀ p₁ p₂ : ℝ) :
    Heisenberg.QuadSteps (fun n => p₀+p₁*n+p₂*(n:ℝ)^2) := by
  intro n
  simp only [Int.cast_add,Int.cast_one,Int.cast_ofNat]
  ring

theorem LocalQuadratic.filtered {B : ℕ} (h : LocalQuadratic D N f) (hd : 0 < D)
    (hb : D + 100*(D+1)^2 ≤ B) :
    ∃ r ≤ B, ∃ T : Table r 2 B, ∃ F : T.G → ℂ, T.BoundedTest F ∧
      ∃ g : ℤ → T.G, T.Adapted g ∧
        (B:ℝ)⁻¹ ≤ ‖𝔼 n ∈ positiveInterval N, (f n:ℂ)*F (g n)‖ := by
  obtain ⟨r,hr,ρ,hρ,hρ',α,t,b,c,p₀,p₁,p₂,Q,hc⟩ := h
  obtain ⟨R,hR,he⟩ := reduce_quadratic Q
  have h₀ : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hk : ρ⁻¹ ≤ (D:ℝ) := (inv_anti₀ (by positivity) hρ).trans_eq (inv_inv _)
  have hbudget : ρ⁻¹ + 100*((r:ℝ)+1)^2 ≤ B := by
    refine le_trans ?_ (show (D:ℝ)+100*((D:ℝ)+1)^2 ≤ B by exact_mod_cast hb)
    gcongr
  obtain ⟨T,F,hF,g,hg,hg'⟩ := heisenberg_test
    (fun n => (n:ℝ) • α + t) (fun n => (n:ℝ) • b + c)
    (fun n => p₀+p₁*n+p₂*(n:ℝ)^2) R (tent ρ) ρ⁻¹ (affine_linear α t)
    (affine_linear b c) (quadratic_polynomial p₀ p₁ p₂) hR (by positivity)
    (tent_norm h₀) (fun v hv => tent_support h₀ v (hρ'.trans hv.le)) (tent_lip h₀) hbudget
  refine ⟨_,le_trans (by nlinarith) hb,T,F,hF,g,hg,?_⟩
  simp_rw [hg',← he]
  exact (inv_anti₀ (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr (by omega : D ≤ B))).trans hc

end SarnakK.Hecke.CoordinateInverse.Derivative
