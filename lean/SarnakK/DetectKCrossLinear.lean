module

public import SarnakK.DetectKCrossPhase

/-! # The first coefficient in a square-group character relation -/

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


variable {σ : ℕ → ℝ}

theorem cross_linear (hu : u.natDegree ≤ d) (p : Polynomial ℝ) (a : ℝ) :
    (cross p u 1).eval a = p.coeff 1+a*(2*u.coeff 2) +
      ∑ i ∈ Finset.range d, ((i+2+1).choose 1 : ℝ) * u.coeff (i+2+1) * a^(i+2) := by
  have h : (hasseDeriv 1 u).natDegree ≤ d+1 :=
    (natDegree_hasseDeriv_le _ _).trans (by omega)
  rw [cross,eval_add,eval_C,eval_range h,Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.choose_succ_self_right,
    Nat.cast_add,Nat.cast_one,pow_zero,pow_one,mul_one,one_mul]
  ring

def crossTail (d : ℕ) := ∑ i ∈ Finset.range d, (i+2+1).choose 1

theorem Paired.linear (h : Paired L M A p u σ) (hu : u.natDegree ≤ d)
    (hl : 0 < L) (ha : A ⊆ Finset.range L) (hq' : q ≤ B)
    (hh : ∀ i ∈ Finset.range d, Near (q*u.coeff (i+2+1)) (B/(L:ℝ)^(i+2+1))) :
    ∀ a ∈ A, Near (q*p.coeff 1+a*(q*(2*u.coeff 2))+(q:ℝ)*σ a)
      ((B*M+B*crossTail d:ℕ)/(L:ℝ)) := by
  intro a h'
  have h₁ := (h a h' 1 Nat.one_pos).nat q
  simp only [cross_linear hu,pow_one,ite_true] at h₁
  let F i := ((i+2+1).choose 1:ℝ) * (B/(L:ℝ)^1)
  have h₂ := Weyl.sum_near (Finset.range d)
    (fun i => (q:ℝ)*(((i+2+1).choose 1:ℝ) * u.coeff (i+2+1) * (a:ℝ)^(i+2))) F
    (fun i hi => Weyl.term_near hl (Finset.mem_range.mp (ha h')).le
      (Nat.cast_nonneg _) _ (hh i hi))
  rw [← Finset.mul_sum] at h₂
  have h₃ := h₁.sub h₂
  have he : (∑ i ∈ Finset.range d, F i) = crossTail d*(B/(L:ℝ)) := by
    rw [crossTail,Nat.cast_sum,Finset.sum_mul]
    simp only [F,pow_one]
  rw [he] at h₃
  have h₄ : (q:ℝ)*(M/L)+(crossTail d:ℝ)*(B/L) ≤ (↑(B*M+B*crossTail d:ℕ):ℝ)/L := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,mul_comm (crossTail d:ℝ)]
    push_cast
    gcongr
  convert h₃.mono h₄ using 1
  ring

theorem linearize (d : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∀ M L : ℕ, 2 ≤ M → M^E ≤ L →
    ∀ A ⊆ Finset.range L, L ≤ M*A.card → ∀ p u : Polynomial ℝ, u.natDegree ≤ d →
    ∀ σ : ℕ → ℝ, Paired L M A p u σ →
    ∃ q : ℕ, 0 < q ∧ q ≤ M^E ∧
    ∀ a ∈ A, Near (q*p.coeff 1+a*(q*(2*u.coeff 2))+(q:ℝ)*σ a) ((M:ℝ)^E/L) := by
  obtain ⟨I,_,hI⟩ := cross_recover (d+1)
  have hc := Weyl.Cost.param.pow I
  have hw := hc.pow (d+1)
  obtain ⟨J,hJ⟩ := hc.add (hw.add ((hw.mul Weyl.Cost.param).add (hw.mul (Weyl.Cost.const (crossTail d)))))
  refine ⟨J+1,Nat.succ_pos _,?_⟩
  intro M L hm hl A ha hd p u hu σ hh
  let B := (M^I)^(d+1)
  have hp : 0 < M := by omega
  have hb : M^I+(B+(B*M+B*crossTail d)) ≤ M^(J+1) :=
    (hJ M hm).trans (Nat.pow_le_pow_right hp (Nat.le_succ _))
  have h₁ (i) (hi : i ∈ Finset.range d) :
      Weyl.Bound L (i+2+1) (M^I) (u.coeff (i+2+1)) := by
    have := Finset.mem_range.mp hi
    refine (hI M L hm (by omega) A ha hd p u (by omega) (i+2) (by omega) (by omega) ?_).2
    intro a ha'
    simpa using hh a ha' (i+2) (by omega)
  obtain ⟨q,hq,hq',hj⟩ := Weyl.joint (Finset.range d) (fun i => i+2+1)
    (fun i => u.coeff (i+2+1)) h₁
  rw [Finset.card_range] at hq' hj
  have hq'' : q ≤ B := hq'.trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))
  have h₂ := hh.linear hu (lt_of_lt_of_le (by positivity) hl) ha hq'' (by
    unfold B
    simpa only [Nat.cast_pow] using hj)
  refine ⟨q,hq,by omega,fun a ha' => (h₂ a ha').mono ?_⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show B*M+B*crossTail d ≤ M^(J+1) by omega))
    (by positivity)

end SarnakK.PrimeTransfer.MarkWave.OneParameter
