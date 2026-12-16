module

public import SarnakK.DetectKPaired

/-! # Detection from the commutator term alone -/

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


theorem paired_nonzero (d : ℕ) :
    ∃ D : ℕ → ℕ, (∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => D (u n))) ∧
      (∀ r, 0 < D r) ∧ ∀ r M L : ℕ, 11 ≤ M → M^D r ≤ L →
    ∀ A ⊆ Finset.range L, L ≤ M*A.card → ∀ p u : Polynomial ℝ, u.natDegree ≤ d →
    ∀ {I : Type} [Fintype I] (κ : I → I → ℤ) (γ : I → ℝ) (x : ℕ → I → ℝ),
      Fintype.card I ≤ r → Fintype.card I+1 ≤ M →
      (∀ i, Short.size M (κ i)) → (∃ i, κ i ≠ 0) →
      (∀ i, |form (κ i) γ| ≤ M) → Lift M γ x →
      Paired L M A p u (fun h => dot (fun i => form (κ i) γ) (x h)) →
      Relation L (M^D r) γ := by
  obtain ⟨E,_,hh⟩ := Paired.nonzero d
  let F := E+1
  refine ⟨fun r => F*bracketCost r+F+2,?_,fun r => Nat.add_pos_right _ (by decide : 0 < 2),?_⟩
  · intro u hu
    exact (((TowerBound.const F).mul (bracketCost_tower hu)).add
      (TowerBound.const F)).add (TowerBound.const 2)
  intro r M L hm hl A ha hd p u hu I _ κ γ x hr hi hk hk' hv hx h
  let W := M^F
  let B := W^bracketCost r
  have hp : 0 < M := by omega
  have hw : M ≤ W := Nat.le_self_pow (by unfold F; omega) _
  have h₁ : M^E ≤ W := Nat.pow_le_pow_right hp (Nat.le_succ _)
  have h₂ : W ≤ B := Nat.le_self_pow (by unfold bracketCost driftCost; exact (show 0 < _ by positivity).ne') _
  have h₃ : B+(B*W)*M ≤ M^(F*bracketCost r+F+2) := by
    rw [pow_add,pow_add,pow_mul]
    have h' : B ≤ B*W*M := (Nat.le_mul_of_pos_right _ (hp.trans_le hw)).trans (Nat.le_mul_of_pos_right _ hp)
    have h'' : B*W*M*2 ≤ B*W*M^2 := by rw [sq,← mul_assoc]; gcongr; omega
    change B+B*W*M ≤ B*W*M^2
    omega
  have hb : B ≤ L := (Nat.le_add_right _ _).trans (h₃.trans hl)
  obtain ⟨q,hq,hq',α,β,hb'⟩ := hh M L (by omega) (h₁.trans (h₂.trans hb)) A ha hd p u hu κ γ x h
  have hc (i : I) : |(q:ℝ)*form (κ i) γ| ≤ W := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have he : (↑(M^E:ℕ):ℝ)*M = W := by unfold W F; push_cast; rw [pow_succ]
    exact (mul_le_mul (Nat.cast_le.mpr hq') (hv i) (by positivity) (by positivity)).trans he.le
  have hh' : Bracket L W A α β (fun i => q*form (κ i) γ) x :=
    fun i hi => (hb' i hi).mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₁) (by positivity))
  rcases hh'.alternative (hm.trans hw) (hi.trans hw) hr hb ha
    (hd.trans (Nat.mul_le_mul_right _ hw)) (hx.mono hw) hc with h₄|h₄
  · exact h₄.mono ((Nat.le_add_right _ _).trans h₃)
  exact (simultaneous_relation h₄ hq (hq'.trans h₁) hk' hk).mono h₃

end SarnakK.PrimeTransfer.MarkWave.OneParameter
