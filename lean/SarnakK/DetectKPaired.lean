module

public import SarnakK.DetectKCrossLinear

/-! # A nonzero commutator matrix in the square-group reduction -/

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


variable {κ : I → I → ℤ}

theorem relation_mul (h : Near ((q:ℝ)*form k γ) (B/(L:ℝ))) (hq : 0 < q)
    (hq' : q ≤ H) (hk : k ≠ 0) (hk' : Short.size M k) :
    Relation L (B+H*M) γ := by
  let a := fun i => (q:ℤ)*k i
  refine ⟨a,?_,?_,?_⟩
  · intro ha
    apply hk
    funext i
    have h' : (q:ℤ)*k i = 0 := congrFun ha i
    exact (mul_eq_zero.mp h').resolve_left (by positivity)
  · intro i
    rw [show a i = (q:ℤ)*k i from rfl,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul hq' (hk' i)).trans (Nat.le_add_left _ _)
  have he : form a γ = q*form k γ := by
    change (∑ i, (a i:ℝ)*γ i) = q*∑ i, (k i:ℝ)*γ i
    simp only [a,Int.cast_mul,Int.cast_natCast,Finset.mul_sum,mul_assoc]
  rw [he]
  exact h.mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity))

theorem simultaneous_relation (h : Simultaneous L B (fun i => q*form (κ i) γ))
    (hq : 0 < q) (hq' : q ≤ H) (hk : ∃ i, κ i ≠ 0) (hk' : ∀ i, Short.size M (κ i)) :
    Relation L (B+(B*H)*M) γ := by
  obtain ⟨a,ha,ha',hh⟩ := h
  obtain ⟨i,hi⟩ := hk
  specialize hh i
  have h' : Near (↑(a.natAbs*q:ℕ)*form (κ i) γ) (B/(L:ℝ)) := by
    rw [Nat.cast_mul,mul_assoc,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rcases le_total 0 (a:ℝ) with h₁|h₁
    · rwa [abs_of_nonneg h₁]
    rw [abs_of_nonpos h₁,neg_mul]
    obtain ⟨n,hn⟩ := hh
    exact ⟨-n,by rw [Int.cast_neg,neg_sub_neg,abs_sub_comm]; exact hn⟩
  exact relation_mul h' (Nat.mul_pos (Int.natAbs_pos.mpr ha) hq) (Nat.mul_le_mul ha' hq') hi (hk' i)

theorem Paired.nonzero (d : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∀ M L : ℕ, 2 ≤ M → M^E ≤ L →
    ∀ A ⊆ Finset.range L, L ≤ M*A.card → ∀ p u : Polynomial ℝ, u.natDegree ≤ d →
    ∀ {I : Type} [Fintype I] (κ : I → I → ℤ) (γ : I → ℝ) (x : ℕ → I → ℝ),
      Paired L M A p u (fun h => dot (fun i => form (κ i) γ) (x h)) →
      ∃ q : ℕ, 0 < q ∧ q ≤ M^E ∧ ∃ α β : ℝ,
        Bracket L (M^E) A α β (fun i => q*form (κ i) γ) x := by
  obtain ⟨E,hE,hh⟩ := linearize d
  refine ⟨E,hE,?_⟩
  intro M L hm hl A ha hd p u hu I _ κ γ x hp
  obtain ⟨q,hq,hq',hj⟩ := hh M L hm hl A ha hd p u hu _ hp
  refine ⟨q,hq,hq',q*(2*u.coeff 2),q*p.coeff 1,?_⟩
  intro i hi
  simpa only [dot,Nat.cast_pow,Finset.mul_sum,mul_assoc] using hj i hi

end SarnakK.PrimeTransfer.MarkWave.OneParameter
