module

public import SarnakK.DetectKMany
public import SarnakK.HeckeBridgeHomogeneous
public import Mathlib.Algebra.Polynomial.Taylor

/-! # Homogeneous coefficients after a directional finite difference -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)


open Polynomial Lifting.Interpolation PolynomialSpace

variable {d j : ℕ} {f : 𝓞 K → ℝ}

theorem delta_span (hf : (Terms.monomials e (d+1)).Spans f) (y : 𝓞 K) :
    (Terms.monomials e d).Spans (delta f y) :=
  (DegreeDrop.first hf y).span

private theorem taylor_shift {P : Polynomial ℝ} (hp : P.natDegree ≤ d+1)
    (hj : j ≤ d) (a : ℝ) :
    (taylor a P).coeff j =
      P.coeff j + (a * (j+1) * P.coeff (j+1) +
        ∑ i ∈ Finset.range (d-j), ((i+2+j).choose j : ℝ) * P.coeff (i+2+j) * a^(i+2)) := by
  have h : (hasseDeriv j P).natDegree ≤ (d-j)+1 :=
    (natDegree_hasseDeriv_le _ _).trans (by omega)
  rw [taylor_coeff,eval_range h,Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,add_comm 1 j,Nat.choose_succ_self_right,
    Nat.cast_add,Nat.cast_one,pow_zero,pow_one,mul_one,one_mul]
  ring

theorem part_delta (hf : (Terms.monomials e (d+1)).Spans f) (hj : j ≤ d)
    (x : 𝓞 K) (h : ℕ) :
    part d j (delta f (h • x)) x =
      h * ((j:ℝ)+1) * part (d+1) (j+1) f x +
        ∑ i ∈ Finset.range (d-j), ((i+2+j).choose j : ℝ) *
          part (d+1) (i+2+j) f x * (h:ℝ)^(i+2) := by
  obtain ⟨P,hp,he⟩ := hf.rays 0 x
  simp only [zero_add] at he
  have h₁ (n : ℕ) : f (n • x + h • x) = (taylor (h:ℝ) P).eval (n:ℝ) := by
    rw [← add_smul,he,taylor_eval,Nat.cast_add]
  rw [← part_independent (delta_span hf (h • x)) (Nat.le_succ d)]
  change part _ _ ((fun t => f (t+h • x))-f) x = _
  rw [map_sub,Pi.sub_apply,part_eq ((natDegree_taylor P h).le.trans hp) h₁]
  simp only [part_eq hp he,taylor_shift hp hj,add_sub_cancel_left]

end SarnakK.PrimeTransfer.MarkWave.Weyl
