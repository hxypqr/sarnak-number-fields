module

public import SarnakK.DetectKPairedNonzero

/-! # The remaining scalar obstruction if all commutator terms vanish -/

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


def Small (L B s i : ℕ) (p : Polynomial ℝ) :=
  ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ ∀ j, i ≤ j → j ≤ s → Near (q*p.coeff j) (B/(L:ℝ)^j)

theorem Small.mono (h : Small L B s j p) (hb : B ≤ M) : Small L M s j p := by
  obtain ⟨q,hq,hq',hh⟩ := h
  exact ⟨q,hq,hq'.trans hb,fun i hi hi' => (hh i hi hi').mono (by gcongr)⟩

theorem small (hb : 2 ≤ B) (h : ∀ i, j ≤ i → i ≤ s → Weyl.Bound L i B (p.coeff i)) :
    Small L (B^(s+2)) s j p := by
  let S := Finset.Icc j s
  have hc : S.card ≤ s+1 := by simp [S]
  obtain ⟨q,hq,hq',hh⟩ := Weyl.joint S id p.coeff
    (fun i hi => h i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  refine ⟨q,hq,hq'.trans (Nat.pow_le_pow_right (by omega) (by omega)),?_⟩
  intro i hi hi'
  apply (hh i (Finset.mem_Icc.mpr ⟨hi,hi'⟩)).mono
  rw [Nat.cast_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ B)) (by omega))
    (by positivity)

theorem paired_zero (s : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∀ M L : ℕ, 2 ≤ M → M^E ≤ L →
    ∀ A ⊆ Finset.range L, L ≤ M*A.card → ∀ p u : Polynomial ℝ, u.natDegree ≤ s →
      Paired L M A p u 0 → Small L (M^E) s 1 p ∧ Small L (M^E) s 2 u := by
  obtain ⟨E,hE,hh⟩ := cross_recover s
  refine ⟨E*(s+2),by positivity,?_⟩
  intro M L hm hl A ha hd p u hu h
  rw [pow_mul] at hl ⊢
  have hb : 2 ≤ M^E := hm.trans (Nat.le_self_pow hE.ne' _)
  have hw : M^E ≤ L := (Nat.le_self_pow (by omega : s+2 ≠ 0) _).trans hl
  have hc (j : ℕ) (hj : 0 < j) (hj' : j ≤ s) :=
    hh M L hm hw A ha hd p u hu j hj hj' (fun i hi => by simpa using h i hi j hj)
  refine ⟨small hb (fun i hi hi' => (hc i hi hi').1),small hb ?_⟩
  intro i hi hi'
  obtain _|i := i
  · omega
  exact (hc i (by omega) (by omega)).2

end SarnakK.PrimeTransfer.MarkWave.OneParameter
