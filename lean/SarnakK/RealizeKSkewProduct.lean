module

public import SarnakK.RealizeKBohrAdd

/-!
# Averaging the skew kernel over a short generalized progression

The product formula uses additivity only at intermediate points in
the same Bohr neighbourhood.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {S : Finset (AddChar G ℂ)} {ρ σ : ℝ} {φ : G → AddChar G ℂ}

omit [Fintype G] in
theorem LocallyAdditive.skew_zero (h : LocallyAdditive φ (bohr S σ))
    (hs : 0 ≤ σ) (x : G) : skew φ x 0 = 1 := by
  have ho : (0:G) ∈ bohr S σ := bohr_zero hs
  have he : φ 0 = 0 := by
    have hp := h 0 ho 0 ho (by rwa [zero_add])
    rw [zero_add] at hp
    exact (add_left_cancel (show φ 0 + φ 0 = φ 0 + 0 from hp.symm.trans (add_zero _).symm))
  simp [skew,he]

theorem LocallyAdditive.skew_nsmul (h : LocallyAdditive φ (bohr S σ))
    (hr : 0 ≤ ρ) {w : G} (hw : w ∈ bohr S ρ) (x : G) (n : ℕ)
    (hn : n*ρ ≤ σ) : skew φ x (n • w) = skew φ x w ^ n := by
  induction n with
  | zero =>
    rw [zero_nsmul,pow_zero,h.skew_zero (by simpa using hn)]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    have hp : n*ρ ≤ σ := by linarith
    have hw' : w ∈ bohr S σ := bohr_mono (by nlinarith) hw
    rw [succ_nsmul,pow_succ,h.skew_add_right
      (bohr_mono hp (bohr_nsmul hw n)) hw' (bohr_mono hn (bohr_add (bohr_nsmul hw n) hw)),ih hp]

theorem LocallyAdditive.skew_sum (h : LocallyAdditive φ (bohr S σ))
    (hr : 0 ≤ ρ) (a : I → G) (ha : ∀ i, a i ∈ bohr S ρ) (x : G) (A : Finset I)
    (hn : A.card * ρ ≤ σ) : skew φ x (∑ i ∈ A, a i) = ∏ i ∈ A, skew φ x (a i) := by
  induction A using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty,h.skew_zero (by simpa using hn)]
  | @insert i A hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm _ ρ] at hn
    have hp : A.card*ρ ≤ σ := by linarith
    have hm := bohr_sum A fun j _ => ha j
    rw [Finset.sum_insert hi,Finset.prod_insert hi,h.skew_add_right
      (bohr_mono (by nlinarith) (ha i)) (bohr_mono hp hm)
      (bohr_mono hn (bohr_add (ha i) hm)),ih hp]

variable [Fintype I] [DecidableEq I] {M : ℕ}

theorem expect_product_family (g : I → Fin M → ℂ) :
    (𝔼 a : I → Fin M, ∏ i, g i (a i)) = ∏ i, 𝔼 j, g i j := by
  simp only [Fintype.expect_eq_sum_div_card,Finset.prod_div_distrib,Fintype.prod_sum,
    Fintype.card_fun,Finset.prod_const,Finset.card_univ,Nat.cast_pow]

theorem LocallyAdditive.skew_progression (h : LocallyAdditive φ (bohr S σ))
    (hr : 0 ≤ ρ) {w : I → G} (hw : ∀ i, w i ∈ bohr S ρ) (x : G)
    (hm : M*ρ ≤ σ) (hn : Fintype.card I * (M*ρ) ≤ σ) :
    (𝔼 a : I → Fin M, skew φ x (∑ i, (a i).val • w i)) =
      ∏ i, 𝔼 j : Fin M, skew φ x (w i) ^ j.val := by
  rw [← expect_product_family (fun i j => skew φ x (w i) ^ j.val)]
  refine Finset.expect_congr rfl fun a _ => ?_
  have hb (i : I) : ((a i).val:ℝ) * ρ ≤ M*ρ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (a i).isLt.le) hr
  have ha (i : I) := bohr_mono (hb i) (bohr_nsmul (hw i) (a i).val)
  rw [h.skew_sum (by positivity) _ ha x _ (by simpa using hn)]
  exact Finset.prod_congr rfl fun i _ => h.skew_nsmul hr (hw i) x _ ((hb i).trans hm)

end SarnakK.Hecke.CoordinateInverse.Derivative
