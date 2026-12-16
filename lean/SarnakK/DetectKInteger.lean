module

public import SarnakK.DetectKBracketAlternative

/-! # Specializing the scalar return-time theorem to an integer interval -/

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


namespace Integer

local notation "e₁" => integralCoordinates ℚ
local notation "ι" => Fin (Module.finrank ℚ ℚ)
local notation "𝕆" => 𝓞 ℚ

def axis : ι := ⟨0,Module.finrank_pos⟩
def unit : 𝕆 := (e₁).symm (fun _ => 1)
def pull (p : Polynomial ℝ) (x : 𝕆) := p.eval (e₁ x axis:ℝ)

theorem unit_part (hp : p.natDegree ≤ d) (j : ℕ) :
    part d j (pull p) unit = p.coeff j := by
  apply part_eq hp
  intro n
  rw [pull,unit,map_nsmul,AddEquiv.apply_symm_apply,Pi.smul_apply,nsmul_eq_mul,mul_one,Int.cast_natCast]

theorem power (n : ℕ) : (Terms.monomials e₁ n).Spans (fun x => (e₁ x axis:ℝ)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Terms.monomial_constant e₁ 0 1
  | succ n ih =>
    have h : (Terms.monomials e₁ 1).Spans (fun x => (e₁ x axis:ℝ)) := by
      simpa only [Terms.monomials,Terms.powers,Terms.constant,Terms.product,
        Terms.affineTerms,one_mul] using (Terms.monomials e₁ 1).term_value ((),some axis)
    simpa only [pow_succ] using ih.times h

theorem span (hp : p.natDegree ≤ d) : (Terms.monomials e₁ d).Spans (pull p) := by
  unfold pull
  simp only [eval_range hp]
  refine Terms.Spans.sums _ (f := fun i x => p.coeff i * (e₁ x axis:ℝ)^i) ?_
  intro i hi
  exact ((power i).raise (by have := Finset.mem_range.mp hi; omega)).scalar _

theorem frequent (hm : 0 < M) (hl : 2*M ≤ L)
    (ha : A ⊆ Finset.range L) (hd : L ≤ M*A.card)
    (hit : ∀ h ∈ A, Near (p.eval (h:ℝ)) ε) : Weyl.Frequent e₁ L (2*M) ε (pull p) := by
  have hw : L ≤ 2*M*(A.erase 0).card := by
    have h₁ : 2 ≤ A.card := Nat.le_of_mul_le_mul_left
      (show M*2 ≤ M*A.card by rw [mul_comm]; omega) hm
    have h₂ : A.card ≤ 2*(A.erase 0).card := by
      by_cases h : 0 ∈ A
      · rw [Finset.card_erase_of_mem h]; omega
      rw [Finset.erase_eq_of_notMem h]; omega
    rw [mul_comm 2 M,mul_assoc]
    exact hd.trans (Nat.mul_le_mul_left _ h₂)
  let φ := fun n : ℕ => fun _ : ι => (⟨(n-1)%L,Nat.mod_lt _ (by omega)⟩ : Fin L)
  have hf (n : ℕ) (hn : n ∈ A.erase 0) : (φ n axis).val+1 = n := by
    obtain ⟨hn',hn''⟩ := Finset.mem_erase.mp hn
    have := Finset.mem_range.mp (ha hn'')
    unfold φ
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  unfold Weyl.Frequent Weyl.Dense
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    show L^Module.finrank ℚ ℚ = L by rw [Module.finrank_self,pow_one]]
  refine hw.trans (Nat.mul_le_mul_left _ (Finset.card_le_card_of_injOn φ ?_ ?_))
  · intro n hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [pull,AddEquiv.apply_symm_apply,Central.gridPoint]
    have hg := congrArg (Nat.cast (R := ℝ)) (hf n hn)
    push_cast at hg ⊢
    rw [add_comm,hg]
    exact hit n (Finset.mem_erase.mp hn).2
  intro i hi j hj he
  exact (hf i hi).symm.trans ((congrArg (fun v => (v axis).val+1) he).trans (hf j hj))

end Integer
end SarnakK.PrimeTransfer.MarkWave.OneParameter
