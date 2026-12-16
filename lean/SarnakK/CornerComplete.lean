module

public import SarnakK.CornerDeck

/-!
# Lipschitz corner completion by triangular integer rounding
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open Finset NumberField DifferenceLaw
open scoped Classical BigOperators

variable {r d : ℕ} {A : Chart r}

set_option maxHeartbeats 900000 in
theorem LatticeLaw.track (ha : LatticeLaw A) (d j : ℕ) (hj : j ≤ r) :
    ∃ k ≥ d, ∀ n ≥ k, ∀ ε : ℝ, 0 ≤ ε → (6:ℝ)^n*ε < 1 →
      ∀ X Y : Bits n → Space r, (∀ i, BitOrder d (fun b => X b i)) →
      (∀ i, BitOrder d (fun b => Y b i)) → ∀ z : Bits n → Fin r → ℤ,
      (∀ b, b ≠ bottomBit n → ∀ i, |gap A (X b) (Y b) (z b) i| ≤ ε) →
      ∃ w, (∀ b, b ≠ bottomBit n → w b = z b) ∧ Tracked A X Y w ε k j := by
  induction j with
  | zero =>
    refine ⟨d,le_rfl,?_⟩
    intro n _ ε _ _ X Y _ _ z _
    exact ⟨z,fun _ _ => rfl,fun i h => (Nat.not_lt_zero i.val h).elim⟩
  | succ j ih =>
    let i : Fin r := ⟨j,hj⟩
    obtain ⟨k,hk,h⟩ := ih (by omega)
    obtain ⟨p,hp⟩ := ha.triangular i
    obtain ⟨l,he⟩ := bitOrder_eval p k
    refine ⟨max k l,hk.trans (le_max_left _ _),?_⟩
    intro n hn ε hε hs X Y hx hy z hz
    obtain ⟨w,hw,hm⟩ := h n ((le_max_left _ _).trans hn) ε hε hs X Y hx hy z hz
    have hp' := he (fun b => shiftVars i (X b) (Y b) (w b)) (by
      rintro ((a|a)|a)
      · exact (hx a).raise hk
      · exact (hy a).raise hk
      · exact (hm a.val a.property).1)
    exact next_matching ha hp hp' ((le_max_right _ _).trans hn) hε hs hz hw hm

/-- The order is fixed before the scale, the original polynomial
coefficients, and the integer choices at the observed vertices. -/
theorem LatticeLaw.completion (ha : LatticeLaw A) (d : ℕ) :
    ∃ k : ℕ, ∀ n ≥ k, ∀ ε : ℝ, 0 ≤ ε → (6:ℝ)^n*ε < 1 →
      ∀ X Y : Bits n → Space r, (∀ i, BitOrder d (fun b => X b i)) →
      (∀ i, BitOrder d (fun b => Y b i)) →
      (∀ b, b ≠ bottomBit n → ∃ z, ‖gap A (X b) (Y b) z‖ ≤ ε) →
      ∃ w, ‖gap A (X (bottomBit n)) (Y (bottomBit n)) w‖ ≤ 3^n * ε := by
  obtain ⟨k,_,h⟩ := ha.track d r le_rfl
  refine ⟨k,?_⟩
  intro n hn ε hε hs X Y hx hy hz
  have hz' (b : Bits n) : ∃ z, b ≠ bottomBit n → ‖gap A (X b) (Y b) z‖ ≤ ε := by
    by_cases hb : b = bottomBit n
    · exact ⟨0,fun h => (h hb).elim⟩
    exact (hz b hb).imp fun _ h _ => h
  choose z hZ using hz'
  obtain ⟨w,_,hw⟩ := h n hn ε hε hs X Y hx hy z (by
    intro b hb i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (hZ b hb))
  refine ⟨w (bottomBit n),(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  intro i
  rw [Real.norm_eq_abs]
  exact (hw i i.isLt).2

end SarnakK.Malcev
