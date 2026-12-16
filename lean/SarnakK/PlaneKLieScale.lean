module

public import SarnakK.PlaneKLieModel

/-!
# An explicit common denominator from the structure constants

The logarithm of the coefficient-height bound grows polynomially in
the dimension and the logarithm of the bracket height. The length of
the universal Lie series only enters through a step-dependent constant.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}

variable {T : Series} {P : ℕ}

def common (T : Series) (B : StructureConstants r s M) (P : ℕ) :=
  2^(P^4) * T.height.factorial *
    (∏ i, ∏ j, ∏ k, (B.c i j k).den)

structure Room (T : Series) (r s M P : ℕ) : Prop where
  start : 8 ≤ P
  step : s+1 ≤ P
  dim : r ≤ P
  ht : T.height ≤ P
  fact : T.height.factorial ≤ P
  length : T.cost+2 ≤ P
  basis : M ≤ 2^P

namespace Room
variable (h : Room T r s M P) (B : StructureConstants r s M)

theorem product_pos : 0 < ∏ i, ∏ j, ∏ k, (B.c i j k).den :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _

theorem first : 2^(P^4) ≤ common T B P :=
  (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans
    (Nat.le_mul_of_pos_right _ (product_pos B))

theorem factor : T.height.factorial ∣ common T B P :=
  dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem divisor (i j k : Fin r) : (B.c i j k).den ∣ common T B P := by
  apply dvd_mul_of_dvd_right
  exact dvd_trans (Finset.dvd_prod_of_mem (fun k => (B.c i j k).den) (Finset.mem_univ k))
    (dvd_trans (Finset.dvd_prod_of_mem (fun j => ∏ k, (B.c i j k).den) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ∏ k, (B.c i j k).den) (Finset.mem_univ i)))

theorem exp_le : 2^P ≤ common T B P :=
  (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) P)).trans (first B)

theorem le : P ≤ common T B P := Nat.lt_two_pow_self.le.trans (exp_le B)

include h

theorem admissible : T.Admissible (common T B P) := ⟨h.ht.trans (le B),factor B⟩

theorem controls [Fintype σ] {w : σ → ℕ} (hw : ∀ i, 0 < w i)
    (hn : Fintype.card σ ≤ r+r) : Controls B (common T B P) w := by
  refine ⟨hw,(le_trans (by decide : 2 ≤ 8) h.start).trans (le B),
    h.dim.trans (le B),h.basis.trans (exp_le B),?_,divisor B⟩
  calc
    _ ≤ (2^P)^(P+P) := (Nat.pow_le_pow_left (h.step.trans Nat.lt_two_pow_self.le) _).trans
      (Nat.pow_le_pow_right (by positivity) (hn.trans (Nat.add_le_add h.dim h.dim)))
    _ ≤ 2^(P^4) := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have hp := h.start
      calc
        _ = 2*P^2 := by ring
        _ ≤ P^2*P^2 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = P^4 := by ring
    _ ≤ _ := first B

theorem product_le : (∏ i, ∏ j, ∏ k, (B.c i j k).den) ≤ 2^(P^4) := by
  calc
    _ ≤ ∏ _i : Fin r, ∏ _j : Fin r, ∏ _k : Fin r, 2^P := by
      apply Finset.prod_le_prod
      intro i _
      apply Finset.prod_le_prod
      intro j _
      apply Finset.prod_le_prod
      exact fun k _ => (B.den i j k).trans h.basis
    _ ≤ 2^(P^4) := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ P*P*P*P := by have := h.dim; gcongr
        _ = P^4 := by ring

theorem upper : common T B P ≤ 2^(P^5) := by
  have hp := h.start
  have hf := h.fact.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide : 4 ≠ 0) P)))
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hf) (h.product_le B)).trans ?_
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.mul_le_mul_right (P^4) (show 3 ≤ P by omega)]

theorem power : expense r s T ≤ P^4 := by
  have hp := h.start
  have hs := h.step
  have h₁ := Nat.mul_le_mul h.dim h.length
  unfold expense
  have h₂ := h.length
  have h₃ : r*(T.cost+2)+2 ≤ 2*(P*P) := by nlinarith
  have h₄ := Nat.mul_le_mul (show s ≤ P by omega) h₃
  have h₅ := Nat.mul_le_mul_right (P^3) (show 4 ≤ P by omega)
  nlinarith [show P ≤ P^3 from Nat.le_self_pow (by decide) _,
    show P*P ≤ P^3 by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)]

theorem final : (common T B P ^ (expense r s T * s))^2 ≤ 2^(P^11) := by
  have hp := h.start
  have hs := h.step
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left (h.upper B) _) _).trans ?_
  rw [← pow_mul,← pow_mul,← mul_assoc]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ P^5*(P^4*P)*P := Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.mul_le_mul h.power (by omega : s ≤ P))) (by omega : 2 ≤ P)
    _ = P^11 := by ring

end Room

end SarnakK.Hecke.CoordinateInverse.Lie
