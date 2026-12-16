module

public import SarnakK.AnalyticKCompletion
public import SarnakK.CharBridgeNonNorm
public import SarnakK.CharBridgeArchNorm

/-! # Matching completed equations with arbitrary regularizations -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField Set Filter Topology PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem CompletedHecke.equation (h : CompletedHecke K) (H : Hypothesis K) :
    NonNormEquation K := by
  intro χ hn
  obtain ⟨P,f,ε,ρ,Ξ,hP,hf,hε,hρ,hd,hg,he⟩ := h χ
  obtain ⟨D⟩ := regularize H χ
  obtain rfl : ρ = none := by
    cases h : ρ with
    | none => rfl
    | some t => exact (hn t (hρ t h)).elim
  have hq := hf.scale_pos
  refine ⟨P,f,ε,P.decomplete _ Ξ,hP,hf,hε,hq,P.decomplete_entire hq hd,?_,
    P.decomplete_strip hq hg,?_⟩
  · intro s hs
    rw [InfinityType.decomplete_right hq hs (he s hs).1, completionPoles,mul_one]
    exact (D.series s hs).summable.hasSum
  · intro s hs
    have hs' : 1 < (1-s).re := by rw [sub_re,one_re]; linarith
    have hl := (he (1-s) hs').2
    rw [sub_sub_cancel] at hl
    rw [InfinityType.decomplete_left hq hε hl, completionPoles,mul_one]

/-- The additional pole factor has its zero on the imaginary axis. -/
def dualPole (ρ : Option ℝ) (s : ℂ) : ℂ :=
  match ρ with
  | none => 1
  | some t => s-(t:ℂ)*I

theorem dualPole_entire (ρ : Option ℝ) : Differentiable ℂ (dualPole ρ) := by
  cases ρ with
  | none => exact differentiable_const _
  | some t => exact differentiable_id.sub_const _

theorem dualPole_lower (ρ : Option ℝ) {s : ℂ} (hs : 7/8 ≤ s.re) :
    1/2 ≤ ‖dualPole ρ s‖ := by
  cases ρ with
  | none => simp [dualPole]; norm_num
  | some t =>
    refine le_trans ?_ (re_le_norm _)
    simp only [dualPole,sub_re,mul_I_re,ofReal_im]
    linarith

variable {χ : HeckeCharacter K} {ρ : Option ℝ}

theorem Regularized.decomplete_eq (D : Regularized χ)
    (hρ : ∀ t, ρ = some t → IdelicPower χ t)
    {L : ℂ → ℂ} (hd : Differentiable ℂ L)
    (he : ∀ s : ℂ, 1 < s.re →
      L s = (∑' J, idealTerm χ s J) * completionPoles ρ s) :
    L = (fun s => D.F s * dualPole ρ s) := by
  cases ρ with
  | none =>
    have hs (s : ℂ) (hs : 1 < s.re) : HasSum (idealTerm χ s) (L s) := by
      rw [he s hs,completionPoles,mul_one]
      exact (D.series s hs).summable.hasSum
    simp only [dualPole,mul_one,D.eq_entire hd hs]
  | some t =>
    have h₁ : AnalyticOnNhd ℂ L univ := fun z _ => hd.analyticAt z
    have h₂ : AnalyticOnNhd ℂ (fun s => D.F s * dualPole (some t) s) univ :=
      fun z _ => (D.entire.mul (dualPole_entire (some t))).analyticAt z
    have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    have hn : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
      hU.mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num)
    apply h₁.eq_of_eventuallyEq h₂ (z₀ := 2)
    filter_upwards [hn] with z hz
    have ht : (∑' J, idealTerm χ z J) = D.f z := (D.series z hz).tsum_eq
    rw [he z hz, ht, D.normalized z hz,D.norm_pole t (hρ t rfl).coefficient,
      completionPoles,poleFactor,dualPole,mul_assoc]

theorem completionPoles_edge {b : ℕ} {φ : V → ℂ} {M : ℝ}
    (hρ : ∀ t, ρ = some t → IdelicPower χ t) (hr : MatchesRay b φ χ)
    (hm : 1 ≤ M) (hM : ArchHeight φ M) {s : ℂ}
    (hs : s.re = -3/2 ∨ s.re = 4) :
    ‖completionPoles ρ s‖ ≤ (2*(3+M+|s.im|))^2 := by
  cases ρ with
  | none =>
    rw [completionPoles, norm_one]
    exact one_le_pow₀ (by linarith [abs_nonneg s.im])
  | some t =>
    have ht := (hρ t rfl).bound hr hM
    have hS : ‖s‖ ≤ 4 + |s.im| := by
      refine (norm_le_abs_re_add_abs_im s).trans ?_
      rcases hs with hs|hs <;> rw [hs] <;> norm_num
    have hu : ‖(t:ℂ)*I‖ ≤ M := by simpa [norm_mul] using ht
    rw [completionPoles,norm_mul,sq]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · have hp := norm_add_le (1:ℂ) ((t:ℂ)*I)
      rw [norm_one] at hp
      exact (norm_sub_le _ _).trans (by linarith [abs_nonneg s.im])
    exact (norm_sub_le _ _).trans (by linarith [abs_nonneg s.im])

end SarnakK.Hecke
