module

public import SarnakK.Hecke

/-! # Smooth test families with polynomially bounded derivatives -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Set Metric
open scoped Classical ContDiff

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure PolySmooth (f : ℕ → E → F) : Prop where
  smooth : ∀ u, ContDiff ℝ ∞ (f u)
  bound : ∀ (R : ℝ), 0 ≤ R → ∀ n : ℕ, ∃ A : ℝ, 1 ≤ A ∧ ∃ m : ℕ,
    ∀ (u i : ℕ), i ≤ n → ∀ x : E, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ i (f u) x‖ ≤ A*((u:ℝ)+1)^m

theorem bounded_jet {f : E → F} (hf : ContDiff ℝ ∞ f) {S : Set E} (hS : IsCompact S) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ i : ℕ, i ≤ n → ∀ x ∈ S, ‖iteratedFDeriv ℝ i f x‖ ≤ A := by
  induction n with
  | zero =>
    obtain ⟨A,h⟩ := hS.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨max 1 A,le_max_left _ _,?_⟩
    intro i hi x hx
    rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero]
    exact (h x hx).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by simp : (n+1:ℕ) ≤ (∞:ℕ∞ω))).continuousOn
    refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
    intro i hi x hx
    rcases eq_or_lt_of_le hi with rfl | hl
    · exact (hB x hx).trans (le_max_right _ _)
    · exact (h i (by omega) x hx).trans (le_max_left _ _)

namespace PolySmooth

theorem fixed [FiniteDimensional ℝ E] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    PolySmooth (fun _ : ℕ => f) := by
  refine ⟨fun _ => hf,?_⟩
  intro R _ n
  obtain ⟨A,hA,h⟩ := bounded_jet hf (isCompact_closedBall (0:E) R) n
  refine ⟨A,hA,0,?_⟩
  intro u i hi x hx
  rw [pow_zero,mul_one]
  exact h i hi x (by rwa [mem_closedBall,dist_zero_right])

theorem param {c : ℕ → F} {A : ℝ} {m : ℕ} (hA : 1 ≤ A)
    (h : ∀ u : ℕ, ‖c u‖ ≤ A*((u:ℝ)+1)^m) :
    PolySmooth (fun (u : ℕ) (_ : E) => c u) := by
  refine ⟨fun _ => contDiff_const,fun _ _ _ => ⟨A,hA,m,?_⟩⟩
  intro u i _ x _
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero]; exact h u
  | succ i =>
    have hA' := zero_lt_one.trans_le hA
    rw [iteratedFDeriv_const_of_ne (by omega : i+1 ≠ 0),Pi.zero_apply,norm_zero]
    positivity

theorem fderiv_fam {f : ℕ → E → F} (hf : PolySmooth f) :
    PolySmooth (fun u => fderiv ℝ (f u)) := by
  refine ⟨fun u => (hf.smooth u).fderiv_right (by simp),?_⟩
  intro R hR n
  obtain ⟨A,hA,m,h⟩ := hf.bound R hR (n+1)
  refine ⟨A,hA,m,?_⟩
  intro u i hi x hx
  rw [norm_iteratedFDeriv_fderiv]
  exact h u (i+1) (by omega) x hx

end PolySmooth
end SarnakK.Hecke