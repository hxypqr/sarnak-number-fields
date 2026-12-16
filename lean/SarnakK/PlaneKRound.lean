module

public import SarnakK.PlaneKLocal
public import SarnakK.RaisingBridgeArchWitness

/-!
# Rounding the angular frequencies of a real row

Each logarithmic coefficient is kept without change. Each angular
coefficient is replaced by an integer, leaving a bounded error.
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

omit [NumberField K] in
theorem ray_char (v : InfinitePlace K) (a : ℝ) :
    ∃ γ : Vˣ →ₜ* Circle, ∀ x, γ x = Circle.exp (a*Real.log (normAtPlace v x.val)) := by
  refine ⟨{ toFun := fun x => Circle.exp (a*Real.log (normAtPlace v x.val))
            map_one' := ?_
            map_mul' := ?_
            continuous_toFun := ?_ },fun _ => rfl⟩
  · change Circle.exp (a*Real.log (normAtPlace v (1:V))) = 1
    simp
  · intro x y
    rw [Units.val_mul,map_mul (normAtPlace v),Real.log_mul (unitPlace_pos x v).ne'
      (unitPlace_pos y v).ne',mul_add,Circle.exp_add]
  exact Circle.exp.continuous.comp (continuous_const.mul
    (((continuous_normAtPlace v).comp Units.continuous_val).log fun x => (unitPlace_pos x v).ne'))

omit [NumberField K] in
theorem evaluate_power (ψ : Vˣ →ₜ* Circle) (x : Vˣ) (a : ℤ) :
    (ψ^a) x = (ψ x)^a := by
  let F : (Vˣ →ₜ* Circle) →* Circle :=
    { toFun := fun χ => χ x
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact map_zpow F ψ a

omit [NumberField K] in
theorem angle_char (v : {v : InfinitePlace K // v.IsComplex}) (a : ℤ) :
    ∃ γ : Vˣ →ₜ* Circle, ∀ x, γ x = Circle.exp ((a:ℝ)*Complex.arg (x.val.2 v)) := by
  let p : V →+* ℂ :=
    { toFun := fun y => y.2 v
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  have hp : Continuous p := (continuous_apply v).comp continuous_snd
  obtain ⟨ψ,hψ⟩ := unit_phase p hp
  refine ⟨ψ^a,fun x => ?_⟩
  have he : ψ x = Circle.exp (Complex.arg (p x.val)) := by
    apply Circle.ext
    rw [hψ,Circle.coe_exp]
    exact (div_eq_iff (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (x.isUnit.map p).ne_zero))).mpr
        ((Complex.norm_mul_exp_arg_mul_I _).symm.trans (mul_comm _ _))
  rw [evaluate_power]
  change (ψ x)^a = Circle.exp ((a:ℝ)*Complex.arg (p x.val))
  rw [he,← Circle.exp_zsmul,zsmul_eq_mul]

theorem round_coordinate (j : J) (a : ℝ) :
    ∃ b : ℝ, |a-b| ≤ 1 ∧
      ∃ γ : Vˣ →ₜ* Circle, ∀ x, γ x = Circle.exp (b*logCoord x j) := by
  unfold logCoord
  cases coordEquiv K j with
  | inl v =>
    exact ⟨a,by simp,ray_char v a⟩
  | inr v =>
    exact ⟨(⌊a⌋:ℝ),by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le a))]
      linarith [Int.lt_floor_add_one a],angle_char v ⌊a⌋⟩

theorem row_character (W : J → ℝ) :
    ∃ (U : J → ℝ) (γ : Vˣ →ₜ* Circle), (∀ j, |W j-U j| ≤ 1) ∧
      ∀ x, γ x = Circle.exp (∑ j, U j * logCoord x j) := by
  choose U hu χ hc using fun j => round_coordinate (K:=K) j (W j)
  suffices ∀ S : Finset J, ∃ γ : Vˣ →ₜ* Circle, ∀ x,
      γ x = Circle.exp (∑ j ∈ S, U j * logCoord x j) by
    obtain ⟨γ,hγ⟩ := this Finset.univ
    exact ⟨U,γ,hu,hγ⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1,fun _ => by simp⟩
  | @insert j S hj ih =>
    obtain ⟨γ,hγ⟩ := ih
    refine ⟨χ j * γ,fun x => ?_⟩
    change χ j x * γ x = _
    rw [hc,hγ,Finset.sum_insert hj,Circle.exp_add]

end SarnakK.PrimeTransfer.ArchPeriod
