module

public import SarnakK.RowBridgeSection
public import SarnakK.RowEnclosure
public import SarnakK.TimedBalance
public import SarnakK.HeckeBridgeSize
public import SarnakK.RaisingBridgeFrame

/-!
# Simultaneous residue representatives in a quadratic box

Two elements at scale n act by operators of norm O(n). Rounding
after division by their product gives a full CRT section inside a
single centred cube of radius O(n²), uniformly for all pairs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke OrdinaryLaw Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "M" => mixedEmbedding.mixedSpace K

theorem multiplier_bound (e : Coordinates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : BallSupply K) (n : ℕ), ∀ p ∈ A.T n,
      ‖timeMul e p‖ ≤ C*n := by
  obtain ⟨L,hL⟩ := timeMul_extension e
  refine ⟨(‖L‖+1)*(‖(1:M)‖+1),by positivity,?_⟩
  intro A n p hp
  obtain ⟨hn,_,h⟩ := (A.full _ _).mp hp
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₁ := Metric.mem_ball.mp h
  rw [dist_eq_norm] at h₁
  have h₂ := norm_sub_norm_le ((n:ℝ)⁻¹ • arch K p) (1:M)
  have h₃ : ‖(n:ℝ)⁻¹ • arch K p‖ ≤ ‖(1:M)‖+1 := by linarith only [h₁,h₂,A.small]
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn'.le),← div_eq_inv_mul,
    div_le_iff₀ hn'] at h₃
  rw [← hL,mul_assoc]
  exact (L.le_opNorm _).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) h₃ (norm_nonneg _) (by positivity))

variable {e : Coordinates K} {p q : 𝓞 K} {t : ℝ}

theorem pair_section (hp : p ≠ 0) (hq : q ≠ 0)
    (hc : IsCoprime (Ideal.span {p}) (Ideal.span {q}))
    (h₁ : ‖timeMul e p‖ ≤ t) (h₂ : ‖timeMul e q‖ ≤ t) :
    ∃ s : LatticeClass p × LatticeClass q → 𝓞 K,
      (∀ r, s r ∈ centredBox e (t^2)) ∧
      ∀ r, (latticeClass p (s r),latticeClass q (s r)) = r := by
  let I := Ideal.span {p}
  let J := Ideal.span {q}
  let T := Ideal.quotientInfEquivQuotientProd I J hc
  have he : Ideal.span {p*q} = I ⊓ J :=
    (Ideal.span_singleton_mul_span_singleton p q).symm.trans (Ideal.mul_eq_inf_of_isCoprime hc)
  obtain ⟨R⟩ := short_section e (mul_ne_zero hp hq) he
  refine ⟨fun r => R.rep (T.symm r),?_,?_⟩
  · intro r
    obtain ⟨x,hx,hx'⟩ := R.small (T.symm r)
    rw [raw_centred e (sq_nonneg _),← hx',timeMul_mul,sq]
    have hq' := ((timeMul e q).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans h₂)
    exact ((timeMul e p).le_opNorm _).trans
      (mul_le_mul h₁ hq' (norm_nonneg _) ((norm_nonneg _).trans h₁))
  · intro r
    exact (congrArg T (R.residue (T.symm r))).trans (T.apply_symm_apply r)

end SarnakK.PrimeTransfer.MarkWave
