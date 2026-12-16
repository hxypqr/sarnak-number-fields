module

public import SarnakK.DetectKControl

/-! # Vectors with a common denominator and a uniform bound -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


theorem Control.pos (h : Control A B) : 0 < B := lt_of_lt_of_le (by decide) h.two

theorem Control.one (h : Control A B) : (1:ℝ) ≤ B := by exact_mod_cast h.pos

variable {I : Type} [Fintype I]

structure ShortVector (B : ℕ) (v : I → ℝ) : Prop where
  norm_le : ‖v‖ ≤ B
  rational : ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ ∀ i, Denom q (v i)

namespace ShortVector

variable {v w : I → ℝ}

theorem mono (h : ShortVector B v) (hb : B ≤ P) : ShortVector P v := by
  obtain ⟨q,hq,hq',hh⟩ := h.rational
  exact ⟨h.norm_le.trans (Nat.cast_le.mpr hb),q,hq,hq'.trans hb,hh⟩

theorem zero (hb : 0 < B) : ShortVector B (0 : I → ℝ) :=
  ⟨by simp,1,one_pos,hb,fun _ => ⟨0,by simp⟩⟩

theorem integer (hb : 0 < B) {v : I → ℤ} (hv : Short.size B v) :
    ShortVector B (Short.row v) := by
  refine ⟨?_,1,one_pos,hb,fun i => ⟨v i,by rw [Nat.cast_one,one_mul]; rfl⟩⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  change |(v i:ℝ)| ≤ _
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact Nat.cast_le.mpr (hv i)

theorem sub (hv : ShortVector B v) (hw : ShortVector B w) (hb : 2 ≤ B) :
    ShortVector (B^2) (v-w) := by
  obtain ⟨q,hq,hq',h₁⟩ := hv.rational
  obtain ⟨m,hm,hm',h₂⟩ := hw.rational
  rw [pow_two]
  refine ⟨(norm_sub_le _ _).trans ((add_le_add hv.norm_le hw.norm_le).trans ?_),
    q*m,Nat.mul_pos hq hm,Nat.mul_le_mul hq' hm',?_⟩
  · rw [Nat.cast_mul,← two_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
  intro i
  obtain ⟨a,ha⟩ := (h₁ i).enlarge (dvd_mul_right q m)
  obtain ⟨b,hb'⟩ := (h₂ i).enlarge (dvd_mul_left m q)
  exact ⟨a-b,by rw [Pi.sub_apply,mul_sub,ha,hb',Int.cast_sub]⟩

end ShortVector

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
