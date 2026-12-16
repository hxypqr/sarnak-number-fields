module

public import SarnakK.DetectKOrbit

/-! # Selecting one large pure character on a finite orbit -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Periodic
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)

variable {I Z : Type} [Fintype I] [Fintype Z] [Nonempty Z]
    {M : ℕ} {f : (I → ℝ) → ℂ} {j : I} {m : ℤ}


variable (g : Z → I → ℝ)

theorem orbit_isolate (hM : 4 ≤ M) (hf : Good M f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (ha : Axis j m f) (h0 : (M:ℝ)⁻¹ ≤ ‖orbit g f 0‖)
    (S : Finset I) :
    ∃ (k : I → ℤ) (u : (I → ℝ) → ℂ),
      (∀ i, (k i).natAbs ≤ budget M S.card) ∧ Good M u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
      ((budget M S.card:ℝ))⁻¹ ≤ ‖orbit g u 0‖ ∧ Axis j m u ∧
      ∀ i ∈ S, Axis i (k i) u := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0,f,by simp,hf,hu,by simpa [budget] using h0,ha,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨k,u,hk,hr,hs,hh,hj,he⟩ := ih
    have hb := budget_ge (M := M) S.card
    obtain ⟨l,hl,hl'⟩ := (hr.orbit g).select i (hM.trans hb) hb hh
    rw [hr.project_orbit] at hl'
    rw [Finset.card_insert_of_notMem hi,budget_step]
    refine ⟨Function.update k i l,project i l u,?_,hr.component _ _,project_unit hs _ _,
      by rwa [Nat.cast_pow],hj.preserve _ _,?_⟩
    · intro a
      by_cases hai : a = i
      · rw [hai,Function.update_self]
        exact hl.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
      rw [Function.update_of_ne hai]
      exact (hk a).trans (Nat.le_self_pow (by decide) _)
    intro a h
    by_cases hai : a = i
    · rw [hai,Function.update_self]
      exact hr.character _ _
    rw [Function.update_of_ne hai]
    exact (he a (by simpa only [Finset.mem_insert,hai,false_or] using h)).preserve _ _

omit [Fintype I] in
theorem Axis.exclude_zero (hm : m ≠ 0) (h : Axis j m f) (h0 : f 0 ≠ 0) :
    ¬Axis j 0 f := by
  intro hz
  let t := (1/2:ℝ)/(m:ℝ)
  have ht : (m:ℝ)*t = 1/2 := mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hm)
  have he := (h 0 t).symm.trans (hz 0 t)
  have hw := mul_right_cancel₀ h0 he
  rw [fourier_zero,← fourier_linear,ht] at hw
  have hh := circle_norm_le (((1/2:ℝ):𝕋))
  rw [hw,sub_self,norm_zero,norm_coe_eq_abs_iff _ one_ne_zero |>.mpr (by norm_num)] at hh
  norm_num at hh

theorem orbit_character (hM : 4 ≤ M) (hf : Good M f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (ha : Axis j m f) (hm : m ≠ 0) (h0 : (M:ℝ)⁻¹ ≤ ‖𝔼 z, f (g z)‖)
    {r : ℕ} (hr : Fintype.card I ≤ r) :
    ∃ k : I → ℤ, k j ≠ 0 ∧ (∀ i, (k i).natAbs ≤ budget M r) ∧
      (budget M r:ℝ)⁻¹ ≤ ‖𝔼 z, fourier 1 ((form k (g z):ℝ):𝕋)‖ := by
  rw [← orbit_zero] at h0
  obtain ⟨k,u,hk,_,hs,hh,hj,he⟩ := orbit_isolate g hM hf hu ha h0 Finset.univ
  have h := budget_mono (M := M) (n := (Finset.univ : Finset I).card) (by omega)
    (by simpa using hr)
  have hp : 0 < budget M (Finset.univ : Finset I).card := lt_of_lt_of_le (by omega) (budget_ge _)
  have he' (i) := he i (Finset.mem_univ _)
  rw [orbit_zero] at hh
  have he'' (z) := eigen he' (g z)
  simp only [he'',← Finset.expect_mul,norm_mul] at hh
  have h₁ : u 0 ≠ 0 := by
    intro hn
    rw [hn,norm_zero,mul_zero] at hh
    exact (not_lt_of_ge hh) (by positivity)
  refine ⟨k,fun h' => Axis.exclude_zero hm hj h₁ (h' ▸ he' j),fun i => (hk i).trans h,?_⟩
  exact (inv_anti₀ (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h)).trans
    (hh.trans (mul_le_of_le_one_right (norm_nonneg _) (hs _)))

end SarnakK.PrimeTransfer.MarkWave.Periodic
