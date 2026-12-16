module

public import SarnakK.DetectKDriftLift

/-! # Adding a torus coordinate for an unrestricted drift -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r B H L M P T : ℕ} {k : I → ℤ}
    {A : Finset ℕ} {ζ γ : I → ℝ} {x : ℕ → I → ℝ} {α β ε : ℝ}


def extend (α : ℝ) (γ : I → ℝ) : Option I → ℝ
  | none => α
  | some i => γ i

def carry (α : ℝ) (x : ℕ → I → ℝ) (h : ℕ) :=
  extend (Int.fract (h*α)) (x h)

omit [Fintype I] in
theorem Lift.extend (hx : Lift M γ x) (hm : 1 ≤ M) (α : ℝ) :
    Lift M (OneParameter.extend α γ) (carry α x) := by
  intro h i
  cases i with
  | none =>
    refine ⟨?_,⌊h*α⌋,rfl⟩
    change |Int.fract (h*α)| ≤ M
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le.trans (by exact_mod_cast hm)
  | some i => exact hx h i

theorem Bracket.extend (h : Bracket L M A α β ζ x) :
    Bracket L M A 0 β (OneParameter.extend 1 ζ) (carry α x) := by
  intro i hi
  obtain ⟨n,hn⟩ := h i hi
  refine ⟨n-⌊i*α⌋,?_⟩
  rw [dot,Fintype.sum_option,Int.cast_sub]
  simp only [carry,OneParameter.extend,Int.fract]
  convert hn using 2
  unfold dot
  ring

theorem Bracket.mixed (hm : 11 ≤ M) (hi : Fintype.card I+1 ≤ M) (hr : Fintype.card I ≤ r)
    (hl : M^driftCost (r+1) < L) (ha : A ⊆ Finset.range L) (hd : L ≤ M*A.card)
    (hx : Lift M γ x) (hz : ∀ i, |ζ i| ≤ M) (h : Bracket L M A α β ζ x) :
    Relation L (M^driftCost (r+1)) γ ∨
      ∃ (q : ℤ) (k : I → ℤ), q ≠ 0 ∧ q.natAbs ≤ M^driftCost (r+1) ∧
        Short.size (M^driftCost (r+1)) k ∧ Near (q*α+form k γ) ((M:ℝ)^driftCost (r+1)/L) := by
  have hz' : ∀ i, |OneParameter.extend 1 ζ i| ≤ M := by
    intro i
    cases i with
    | none => rw [OneParameter.extend,abs_one]; exact_mod_cast (by omega : 1 ≤ M)
    | some i => exact hz i
  have hp : 0 < L := by omega
  obtain ⟨v,hv,hv',hh⟩ := h.extend.relation (r := r+1) hm
    (by rwa [Fintype.card_option]) (by rw [Fintype.card_option]; omega) hl.le ha hd
    (hx.extend (by omega) α) hz' (by simp) ⟨none,by
      rw [OneParameter.extend,abs_one,div_lt_one (by positivity)]; exact_mod_cast hl⟩
  let k := fun i => v (some i)
  have hk : Short.size (M^driftCost (r+1)) k := fun i => hv' _
  have he : form v (OneParameter.extend α γ) = v none*α + form k γ := by
    change (∑ i, (v i:ℝ)*OneParameter.extend α γ i) = _
    rw [Fintype.sum_option]
    rfl
  rw [he] at hh
  by_cases h₀ : v none = 0
  · rw [h₀,Int.cast_zero,zero_mul,zero_add] at hh
    refine Or.inl ⟨k,?_,hk,hh⟩
    intro h'
    apply hv
    funext i
    cases i with
    | none => exact h₀
    | some i => exact congrFun h' i
  exact Or.inr ⟨v none,k,h₀,hv' _,hk,by rwa [Nat.cast_pow] at hh⟩

end SarnakK.PrimeTransfer.MarkWave.OneParameter
