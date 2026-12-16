module

public import SarnakK.PlaneKRound

/-!
# Approximation of a log row by a character on a prescribed period quotient
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

variable (R : ArchPeriod K)

theorem descend_character (γ : Vˣ →ₜ* Circle) (h : ∀ z, γ (R.cell z) = 1) :
    ∃ χ : R.Torus →ₜ* Circle, ∀ x, χ (R.project x) = γ x := by
  have hk : R.periods ≤ γ.toMonoidHom.ker := by
    rintro _ ⟨z,rfl⟩
    exact h z
  exact ⟨{ toMonoidHom := QuotientGroup.lift _ γ.toMonoidHom hk
           continuous_toFun :=
             (QuotientGroup.isQuotientMap_mk R.periods).continuous_iff.mpr
               (map_continuous γ) },fun _ => rfl⟩

theorem torus_round_ray (v : InfinitePlace K) (a : ℝ) :
    ∃ b : ℝ, |a-b| ≤ 1+8/R.step ∧
      ∃ γ : R.Torus →ₜ* Circle, ∀ x : Vˣ,
        γ (R.project x) = Circle.exp (b*Real.log (normAtPlace v x.val)) := by
  have hp := R.pos
  let c := 2*Real.pi/R.step
  have hc : 0 < c := by unfold c; positivity
  let k := ⌊a/c⌋
  have ht (z : InfinitePlace K → ℤ) : ((R.placeLog v)^k) (R.cell z) = 1 := by
    rw [evaluate_power]
    change (Circle.exp (2 * Real.pi * (Real.log (normAtPlace v (R.cell z).val) / R.step)))^k = 1
    rw [R.cell_norm,Real.log_exp,mul_div_cancel_right₀ _ R.pos.ne',Circle.exp_two_pi_mul_int,
      one_zpow]
  obtain ⟨χ,hχ'⟩ := R.descend_character _ ht
  refine ⟨(k:ℝ)*c,?_,χ,?_⟩
  · have hlo : (k:ℝ)*c ≤ a := (le_div_iff₀ hc).mp (Int.floor_le _)
    have hhi : a < ((k:ℝ)+1)*c := (div_lt_iff₀ hc).mp (Int.lt_floor_add_one _)
    have h8 : c ≤ 8 / R.step :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hp.le
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith
  intro x
  rw [hχ',evaluate_power]
  change (Circle.exp (2 * Real.pi * (Real.log (normAtPlace v x.val) / R.step)))^k = _
  rw [← Circle.exp_zsmul,zsmul_eq_mul]
  congr 1
  unfold c
  ring

theorem torus_round_coordinate (j : J) (a : ℝ) :
    ∃ b : ℝ, |a-b| ≤ 1+8/R.step ∧
      ∃ γ : R.Torus →ₜ* Circle, ∀ x, γ (R.project x) = Circle.exp (b*logCoord x j) := by
  unfold logCoord
  cases coordEquiv K j with
  | inl v => exact R.torus_round_ray v a
  | inr v =>
    obtain ⟨ψ,hψ⟩ := angle_char v ⌊a⌋
    have h (z : InfinitePlace K → ℤ) : ψ (R.cell z) = 1 := by
      rw [hψ]
      change Circle.exp ((⌊a⌋:ℝ)*Complex.arg (Real.exp ((z v.val:ℝ)*R.step) : ℂ)) = 1
      rw [Complex.arg_ofReal_of_nonneg (Real.exp_pos _).le,mul_zero,Circle.exp_zero]
    obtain ⟨χ,hχ⟩ := R.descend_character ψ h
    refine ⟨(⌊a⌋:ℝ),?_,χ,fun x => (hχ x).trans (hψ x)⟩
    have hp := R.pos
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le a))]
    linarith [Int.lt_floor_add_one a,show 0 < 8/R.step by positivity]

theorem torus_row_character (W : J → ℝ) :
    ∃ (U : J → ℝ) (γ : R.Torus →ₜ* Circle), (∀ j, |W j-U j| ≤ 1+8/R.step) ∧
      ∀ x, γ (R.project x) = Circle.exp (∑ j, U j * logCoord x j) := by
  choose U hu χ hc using fun j => R.torus_round_coordinate j (W j)
  suffices ∀ S : Finset J, ∃ γ : R.Torus →ₜ* Circle, ∀ x,
      γ (R.project x) = Circle.exp (∑ j ∈ S, U j * logCoord x j) by
    obtain ⟨γ,hγ⟩ := this Finset.univ
    exact ⟨U,γ,hu,hγ⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1,fun _ => by simp⟩
  | @insert j S hj ih =>
    obtain ⟨γ,hγ⟩ := ih
    refine ⟨χ j * γ,fun x => ?_⟩
    change χ j (R.project x) * γ (R.project x) = _
    rw [hc,hγ,Finset.sum_insert hj,Circle.exp_add]

end SarnakK.PrimeTransfer.ArchPeriod
