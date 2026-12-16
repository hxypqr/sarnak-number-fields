module

public import SarnakK.DetectKIntegerLift

/-! # Scalar polynomial relations arising from a square-group character -/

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


def cross (p u : Polynomial ℝ) (i : ℕ) :=
  C (p.coeff i-u.coeff i)+hasseDeriv i u

theorem cross_degree (hu : u.natDegree ≤ d) (p : Polynomial ℝ) (j : ℕ) :
    (cross p u j).natDegree ≤ d := by
  unfold cross
  exact (natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans hu)))

theorem cross_zero (p u : Polynomial ℝ) (j : ℕ) : (cross p u j).coeff 0 = p.coeff j := by
  simp [cross,hasseDeriv_coeff]

theorem cross_one (p u : Polynomial ℝ) (j : ℕ) :
    (cross p u j).coeff 1 = ((j+1:ℕ):ℝ)*u.coeff (j+1) := by
  simp [cross,hasseDeriv_coeff,add_comm 1 j]

theorem cross_eval (p u : Polynomial ℝ) (j : ℕ) (x : ℝ) :
    (cross p u j).eval x = p.coeff j + (taylor x u).coeff j - u.coeff j := by
  rw [cross,eval_add,eval_C,taylor_coeff]
  ring

def Paired (L M : ℕ) (A : Finset ℕ) (p u : Polynomial ℝ) (σ : ℕ → ℝ) :=
  ∀ h ∈ A, ∀ i : ℕ, 0 < i →
    Near ((cross p u i).eval (h:ℝ) + (if i = 1 then σ h else 0)) (M/(L:ℝ)^i)

theorem cross_recover (d : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∀ M L : ℕ, 2 ≤ M → M^E ≤ L →
    ∀ A ⊆ Finset.range L, L ≤ M*A.card → ∀ p u : Polynomial ℝ, u.natDegree ≤ d →
    ∀ j, 0 < j → j ≤ d →
    (∀ h ∈ A, Near ((cross p u j).eval (h:ℝ)) (M/(L:ℝ)^j)) →
    Weyl.Bound L j (M^E) (p.coeff j) ∧ Weyl.Bound L (j+1) (M^E) (u.coeff (j+1)) := by
  obtain ⟨I,_,hI⟩ := integer_coefficients d
  have hc := Weyl.Cost.param.pow I
  obtain ⟨J,hJ⟩ := (hc.mul Weyl.Cost.param).add (hc.mul (Weyl.Cost.const (d+1)))
  refine ⟨J+1,Nat.succ_pos _,?_⟩
  intro M L hm hl A ha hd p u hu j hj hj' hit
  have hb : M^I*M+M^I*(d+1) ≤ M^(J+1) :=
    (hJ M hm).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have hw := Nat.le_mul_of_pos_right (M^I) (by omega : 0 < M)
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hε : (M:ℝ)^I*(M/(L:ℝ)^j) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity)]
    exact_mod_cast (show M^I*M ≤ L by omega).trans (Nat.le_self_pow hj.ne' _)
  have h := hI M L hm (by omega) _ (by positivity) hε A ha hd _ (cross_degree hu p j) hit
  have hh : (↑(M^I:ℕ):ℝ)*M ≤ ↑(M^(J+1):ℕ) := by exact_mod_cast (show M^I*M ≤ M^(J+1) by omega)
  constructor
  · obtain ⟨q,hq,hq',ht⟩ := h 0 (Nat.zero_le d)
    rw [cross_zero,pow_zero,div_one,← mul_div_assoc] at ht
    exact ⟨q,hq,by omega,ht.mono (div_le_div_of_nonneg_right hh (by positivity))⟩
  obtain ⟨q,hq,hq',ht⟩ := h 1 (by omega)
  rw [cross_one,← mul_assoc,← Nat.cast_mul,pow_one,← mul_div_assoc,div_div,← pow_succ] at ht
  exact ⟨q*(j+1),by positivity,(Nat.mul_le_mul hq' (Nat.succ_le_succ hj')).trans (show M^I*(d+1) ≤ M^(J+1) by omega),
    ht.mono (div_le_div_of_nonneg_right hh (by positivity))⟩

end SarnakK.PrimeTransfer.MarkWave.OneParameter
