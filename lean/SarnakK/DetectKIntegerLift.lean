module

public import SarnakK.DetectKInteger

/-! # Sharp coefficient bounds on integer intervals including the constant term -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r B H L M P T : ℕ} {k : I → ℤ}
    {A : Finset ℕ} {ζ γ : I → ℝ} {x : ℕ → I → ℝ} {α β ε : ℝ}

open Polynomial Interpolation
variable {s d j q : ℕ} {p u : Polynomial ℝ}


theorem integer_coefficients (d : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∀ M L : ℕ, 2 ≤ M → M^E ≤ L → ∀ ε : ℝ, 0 < ε → (M:ℝ)^E*ε ≤ 1 →
    ∀ A ⊆ Finset.range L, L ≤ M*A.card → ∀ p : Polynomial ℝ, p.natDegree ≤ d →
    (∀ h ∈ A, Near (p.eval (h:ℝ)) ε) →
    ∀ j ≤ d, Weyl.Tight L j (M^E) ε (p.coeff j) := by
  let e := integralCoordinates ℚ
  obtain ⟨I,hI⟩ := Weyl.frequent_coefficients e d {Integer.unit}
  obtain ⟨J,hJ⟩ := Weyl.frequent_constant e d
  have hc := (Weyl.Cost.const 2).mul Weyl.Cost.param
  obtain ⟨E,hE⟩ := (hc.add (hc.pow I)).add (hc.pow J)
  refine ⟨E+1,Nat.succ_pos _,?_⟩
  intro M L hm hl ε he hε A ha hd p hp hit j hj
  have hb : 2*M + (2*M)^I + (2*M)^J ≤ M^(E+1) :=
    (hE M hm).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have hu {i : ℕ} (hi : (2*M)^i ≤ M^(E+1)) : (↑(2*M:ℕ):ℝ)^i * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (↑(2*M:ℕ):ℝ)^i ≤ (M:ℝ)^(E+1)) he.le).trans hε
  have hh := Integer.frequent (by omega) (by omega) ha hd hit
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · have hz := hJ (2*M) L (by omega) (by omega) ε he (hu (by omega)) _ (Integer.span hp) hh
    rw [Integer.pull,map_zero,Pi.zero_apply,Int.cast_zero,← coeff_zero_eq_eval_zero] at hz
    exact hz.mono (by omega) he.le
  have hz := hI (2*M) L (by omega) (by omega) ε he (hu (by omega)) _ (Integer.span hp) hh
    Integer.unit (Finset.mem_singleton_self _) j hj' hj
  rw [Integer.unit_part hp] at hz
  exact hz.mono (by omega) he.le

end SarnakK.PrimeTransfer.MarkWave.OneParameter
