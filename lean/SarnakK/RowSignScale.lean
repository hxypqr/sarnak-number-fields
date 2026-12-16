module

public import SarnakK.RowSignCosetSum
public import SarnakK.RowSignInner

/-!
# Normalizing all slice cube sums at the common geometric scale
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

open NumberField Hecke PrimeTransfer

variable {K : Type} [Field K] [NumberField K] {p : 𝓞 K}
local notation "dK" => Module.finrank ℚ K

/-- Average of the powers on all local residue words. -/
def sliceAverage (B : Finset (𝓞 K)) (p : 𝓞 K) [Fintype (LatticeClass p)]
    (s : ℕ) (f : 𝓞 K → ℂ) : ℝ :=
  𝔼 r : LatticeClass p, complexBoxUniformity (sliceSupport B p r) s
    (fun u => f (slicePoint B p r u)) ^ (2^s : ℕ)

theorem complexBoxUniformity_scale {A G : Type} [AddCommGroup A] [AddCommGroup G]
    [Fintype G] {B : Finset A} {ρ : A →+ G} (hB : PreservesDiff B ρ)
    (n : ℕ) (f : A → ℂ) {γ : ℝ} (hγ : γ ≤ ((cubesIn B (n+1)).card : ℝ)) :
    γ * complexBoxUniformity B (n+1) f ^ (2^(n+1) : ℕ) ≤ complexCubeSum B (n+1) f := by
  rw [complexBoxUniformity_pow hB]
  by_cases hb : (cubesIn B (n+1)).card = 0
  · rw [hb,Nat.cast_zero,div_zero,mul_zero]
    exact complexCubeSum_nonneg hB n f
  have hp : 0 < ((cubesIn B (n+1)).card : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_right hγ
    (div_nonneg (complexCubeSum_nonneg hB n f) hp.le)).trans_eq
    (mul_div_cancel₀ _ hp.ne')

theorem sliceAverage_scale [Fintype (LatticeClass p)] (e : Coordinates K) (N : ℕ)
    (hp : p ≠ 0) (n : ℕ) (f : 𝓞 K → ℂ) {γ : ℝ}
    (hγ : ∀ r, γ ≤ ((cubesIn (sliceSupport (cube e N) p r) (n+1)).card : ℝ)) :
    γ * sliceAverage (cube e N) p (n+1) f ≤
      restrictedCubeSum (cube e N) (List.replicate (n+1) (Ideal.span {p}).toAddSubgroup) f /
        (Ideal.absNorm (Ideal.span {p}) : ℝ) := by
  let I := Ideal.span {p}
  have hn : 0 < Ideal.absNorm I := by
    rw [Nat.pos_iff_ne_zero,Ne,Ideal.absNorm_eq_zero_iff,Ideal.span_singleton_eq_bot]
    exact hp
  let Q := Ideal.absNorm I * (2*N+1)
  have hQ : 0 < Q := Nat.mul_pos hn (Nat.succ_pos _)
  have hh : 2*N ≤ Q := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hn)
  have := modRing_finite K hQ
  let _ := Fintype.ofFinite (ModRing K Q)
  have hq : Ideal.absNorm (Ideal.span {p}) ∣ Q := dvd_mul_right _ _
  have hB := preservesDiff_cube e hh
  rw [restrictedCubeSum_slices hB hp hq,← ideal_quotient_card,sliceAverage,
    Finset.mul_expect,Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ =>
    complexBoxUniformity_scale (sliceSupport_preserves hq hB hp r) n _ (hγ r))
    (by positivity)

theorem sliceAverage_scale_uniform (e : Coordinates K) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : BallSupply K) (P N : ℕ), C*P ≤ N →
      ∀ p ∈ A.T P, ∀ [Fintype (LatticeClass p)], ∀ f : 𝓞 K → ℂ,
        ((N:ℝ)/(C*P))^(dK*(n+2)) * sliceAverage (cube e N) p (n+1) f ≤
          restrictedCubeSum (cube e N) (List.replicate (n+1) (Ideal.span {p}).toAddSubgroup) f /
            (Ideal.absNorm (Ideal.span {p}) : ℝ) := by
  obtain ⟨C,hC,h⟩ := slice_cube_lower e (n+1)
  refine ⟨C,hC,?_⟩
  intro A P N hN p hp _ f
  have hp' : p ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (A.bounds P p hp).1.ne_zero
  exact sliceAverage_scale e N hp' n f (h A P N hN p hp)

end SarnakK
