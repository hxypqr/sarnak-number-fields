module

public import SarnakK.DetectKDrift

/-! # A large bracket coefficient forces a linear relation -/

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


theorem dot_scale (ζ y : I → ℝ) (u : ℝ) :
    dot (fun i => ζ i/u) y = dot ζ y/u := by
  simp only [dot,Finset.sum_div,div_mul_eq_mul_div]

theorem Bracket.relation (hm : 11 ≤ M) (hi : Fintype.card I ≤ M) (hr : Fintype.card I ≤ r)
    (hl : M^driftCost r ≤ L) (ha : A ⊆ Finset.range L) (hd : L ≤ M*A.card)
    (hx : Lift M γ x) (hz : ∀ i, |ζ i| ≤ M)
    (hu : (L:ℝ)*|α| ≤ M) (h : Bracket L M A α β ζ x)
    (hn : ∃ i, (M:ℝ)^driftCost r / L < |ζ i|) :
    Relation L (M^driftCost r) γ := by
  obtain ⟨i,hi'⟩ := hn
  let _ : Nonempty I := ⟨i⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |ζ i|) Finset.univ_nonempty
  let U := |ζ j|
  have h₁ : (M:ℝ)^driftCost r/L < U := hi'.trans_le (hj i (Finset.mem_univ _))
  have h₂ : 0 < U := lt_of_le_of_lt (by positivity) h₁
  have h₃ : M ≤ M^10 := Nat.le_self_pow (by omega) _
  have h₄ : M ≤ M^driftCost r := Nat.le_self_pow (by unfold driftCost; omega) _
  have h₅ : (M:ℝ)/L ≤ U := le_trans
    (div_le_div_of_nonneg_right (by exact_mod_cast h₄ : (M:ℝ) ≤ M^driftCost r) (by positivity)) h₁.le
  obtain ⟨b,S,hS,hS',hh⟩ := h.absolute hm hi (h₄.trans hl) ha hd hx hz hu
  have h₆ := drift hm hi ((drift_budget r hm).trans hl) (hS.trans ha) hS' hx h₅
    (fun i => hj i (Finset.mem_univ _)) hh
  have h₇ : 8*M^10 ≤ L := by
    refine le_trans ?_ hl
    exact (Nat.mul_le_mul_right _ (by omega : 8 ≤ M)).trans
      (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by unfold driftCost normalizeCost; omega))
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hnorm : Relation L ((M^10)^normalizeCost r) γ := by
    refine normalize (ζ := fun i => ζ i/U) (α := α/U) (β := b/U)
      (hm.trans h₃) hr (hi.trans h₃) h₇ (hS.trans ha) (hS'.trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))))
      (hx.mono h₃) ?_ ⟨j,?_⟩ ?_ ?_
    · intro i
      rw [abs_div,abs_of_pos h₂,div_le_one h₂]
      exact hj i (Finset.mem_univ _)
    · rw [abs_div,abs_of_pos h₂]
      exact div_self h₂.ne'
    · rw [abs_div,abs_of_pos h₂,← mul_div_assoc,div_le_iff₀ h₂,Nat.cast_pow]
      exact h₆
    intro i hi
    rw [dot_scale,← mul_div_assoc,← add_div,← add_div,abs_div,abs_of_pos h₂,Nat.cast_pow]
    refine (div_le_div_of_nonneg_right (hh i hi) h₂.le).trans ?_
    rw [div_le_div_iff₀ h₂ (by positivity),one_mul]
    rw [driftCost,pow_succ',pow_mul] at h₁
    convert h₁.le using 1
    ring
  exact hnorm.mono (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by unfold driftCost; omega))

end SarnakK.PrimeTransfer.MarkWave.OneParameter
