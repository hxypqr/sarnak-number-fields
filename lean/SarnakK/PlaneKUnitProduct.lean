module

public import SarnakK.RealizeKPhase

/-!
# Unit complex phases and finite product estimates
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Malcev
open scoped Classical BigOperators

variable {r N D C : ℕ} {ρ : ℝ} {f : ℤ → ℝ}

theorem phase_surjective {z : ℂ} (hz : ‖z‖ = 1) : ∃ t : ℝ, Torus.phase t = z := by
  let u : Circle := ⟨z,by simp [Submonoid.unitSphere,hz]⟩
  obtain ⟨x,hx⟩ := Circle.exp_surjective u
  refine ⟨x/(2*Real.pi),?_⟩
  rw [Torus.phase,mul_div_cancel₀ _ (by positivity),hx]

theorem phase_sum {ι : Type} (A : Finset ι) (f : ι → ℝ) :
    Torus.phase (∑ i ∈ A, f i) = ∏ i ∈ A, Torus.phase (f i) := by
  induction A using Finset.induction_on with
  | empty => simp [Torus.phase]
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Torus.phase_add,ih]

theorem phase_zpow (x : ℝ) (n : ℤ) :
    Torus.phase (x*n) = Torus.phase x ^ n := by
  rw [Torus.phase,Torus.phase,← mul_assoc,mul_comm _ (n:ℝ),Circle.exp_intCast_mul,Circle.coe_zpow]

theorem product_norm {ι : Type} {f : ι → ℂ} (hf : ∀ i, ‖f i‖ = 1) (A : Finset ι) :
    ‖∏ i ∈ A, f i‖ = 1 := by simp [norm_prod,hf]

theorem product_distance {ι : Type} {f g : ι → ℂ} (hf : ∀ i, ‖f i‖ = 1)
    (hg : ∀ i, ‖g i‖ = 1) {ε : ℝ} (h : ∀ i, ‖f i - g i‖ ≤ ε) (A : Finset ι) :
    ‖(∏ i ∈ A, f i) - (∏ i ∈ A, g i)‖ ≤ (A.card:ℝ)*ε := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have he : f i * (∏ j ∈ A, f j) - g i * (∏ j ∈ A, g j) =
        f i * ((∏ j ∈ A, f j)-(∏ j ∈ A, g j)) + (f i - g i)*(∏ j ∈ A, g j) := by ring
    rw [he]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,hf,one_mul,product_norm hg,mul_one]
    exact add_le_add ih (h i)

end SarnakK.Hecke.CoordinateInverse.Derivative
