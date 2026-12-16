module

public import SarnakK.HeckeBridgeProfiles
public import SarnakK.TotalPair

/-!
# A uniform bound on the marked pairing

Move all the marks onto a bounded test. The averaging operators
preserve its uniform bound, even if one cell has very small reciprocal
mass. Only the unmarked annulus at the last radius has to be counted.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {A : BallSupply K} {P : Finset (𝓞 K)} {i u : ℕ} {ξ c : ℝ}

set_option maxHeartbeats 900000 in
theorem cell_pair_unit (hp : A.Cell i ξ c P) (hi : i < u) (hu : (A.T (2^u)).Nonempty)
    (j : ℕ) {L X : ℝ} (hL : 0 < L)
    {F : 𝓞 K → ℂ} (hout : ∀ x ∉ annulus K (2*L) X, F x = 0) (hf : ∀ x, ‖F x‖ ≤ 1) :
    |totalPair P (A.T (2^u)) j F| ≤
      harmonicMoment (annulus K (4*(2^j*L)) (X/((2^i : ℕ) : ℝ)^j/((2^u : ℕ) : ℝ)))
        (fun _ => 1) := by
  have hq : ∀ q ∈ A.T (2^u), Prime (Ideal.span {q}) := fun q h => (A.bounds _ q h).1
  induction j generalizing L X F with
  | zero =>
    have he : level P (orderedMass (A.T (2^u)) 1) 0 =
        level (A.T (2^u)) (fun _ => 1) 1 := by
      funext x
      simp only [level,orderedMass,mul_one]
    rw [pow_zero,pow_zero,one_mul,div_one,totalPair_eq _ _ _ F _ hout,he,
      trlevels _ hq _ (fun _ _ _ => rfl) _ _ hout 0,
      dyadic_harmonic A.T A.scaled (by positivity) hL _ _
        (lower_vanishes _ _ _ hout)]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [level,orderedMass,mul_one,norm_one,one_pow,norm_div,norm_mul,
      Complex.norm_real,Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _)
      (abs_weight_le_one _ _)).trans (norm_lower_le_one hu hq F hf x)) (norm_nonneg _)
  | succ j ih =>
    have hsep : ∀ p ∈ P, ∀ q ∈ A.T (2^u), Ideal.span {q} ≠ Ideal.span {p} := by
      intro p h₁ q h₂ he
      exact hi.ne (dyadic_ideal_unique A.T A.inj A.bounds i u p (hp.1 h₁) q h₂ he.symm).1
    have hs : (Function.support F).Finite :=
      (annulus K (2*L) X).finite_toSet.subset fun x hx =>
        Classical.byContradiction fun h => hx (hout _ h)
    have hv : ∀ x ∉ annulus K (2*(2*L)) (X/((2^i : ℕ) : ℝ)), lower P F x = 0 := by
      rw [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
      intro x hx
      exact lower_vanishes _ _ _ hout x fun p h₁ h₂ =>
        hx (dyadic_mem_annulus_of_mul (by positivity) hL (A.scaled _ p (hp.1 h₁)) h₂)
    rw [totalPair_lower _ _ hp.prime hq hsep j F hs,pow_succ (2:ℝ),mul_assoc (2^j:ℝ),
      pow_succ' (((2^i : ℕ) : ℝ)),← div_div]
    exact ih (by positivity) hv (norm_lower_le_one hp.2.1 hp.prime _ hf)

theorem cell_pair_bound (hp : A.Cell i ξ c P) (hi : i < u) (hu : (A.T (2^u)).Nonempty)
    (j : ℕ) {L X δ : ℝ} (hL : 0 < L) (hd : 0 < δ)
    {F : 𝓞 K → ℂ} (hout : ∀ x ∉ annulus K (2*L) X, F x = 0) (hf : ∀ x, ‖F x‖ ≤ δ) :
    |totalPair P (A.T (2^u)) j F| ≤ δ *
      harmonicMoment (annulus K (4*(2^j*L)) (X/((2^i : ℕ) : ℝ)^j/((2^u : ℕ) : ℝ)))
        (fun _ => 1) := by
  have h := cell_pair_unit hp hi hu j hL (X := X) (F := δ⁻¹ • F)
    (fun x hx => by simp [hout x hx]) (fun x => by
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),← div_eq_inv_mul]
      exact (div_le_one hd).mpr (hf x))
  rw [totalPair_scale,abs_mul,abs_of_pos (inv_pos.mpr hd),← div_eq_inv_mul,div_le_iff₀ hd,
    mul_comm _ δ] at h
  exact h

end SarnakK.PrimeTransfer
