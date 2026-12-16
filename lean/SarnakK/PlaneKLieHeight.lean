module

public import SarnakK.MarkWaveScaledPoly
public import SarnakK.RealizeKFiltered

/-!
# Common denominators for polynomial operations in the Lie algebra

A polynomial of cost n has denominator dividing D^n and numerators of
the coefficients at this common denominator bounded by (D^n)^2.
Costs add under multiplication. Summing at most D terms of one cost
increases that cost by at most one.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}

def Cost (D n : ℕ) (p : MvPolynomial σ ℚ) : Prop := ScaledPoly (D^n) ((D^n)^2) p

namespace Cost

variable {p q : MvPolynomial σ ℚ}

theorem zero : Cost D n (0 : MvPolynomial σ ℚ) :=
  fun _ => ScaledCoeff.zero

theorem var (i : σ) : Cost D 0 (X i) := by
  intro m
  rw [coeff_X]
  split
  · simpa using ScaledCoeff.one
  exact ScaledCoeff.zero

theorem constant {c : ℚ} (hc : c.den ∣ D) (hn : c.num.natAbs ≤ D) :
    Cost D 1 (C c : MvPolynomial σ ℚ) := by
  apply ScaledPoly.constant
  rw [pow_one,sq]
  obtain ⟨m,hm⟩ := hc
  refine ⟨(m:ℤ)*c.num,?_,?_⟩
  · rw [hm,Nat.cast_mul,mul_comm (c.den:ℚ),mul_assoc,c.den_mul_eq_num,
      Int.cast_mul,Int.cast_natCast]
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul (hm.symm ▸ Nat.le_mul_of_pos_left m c.den_pos) hn

theorem neg (h : Cost D n p) : Cost D n (-p) := by
  intro m
  obtain ⟨z,hz,ha⟩ := h m
  exact ⟨-z,by rw [coeff_neg,mul_neg,hz,Int.cast_neg],by simpa using ha⟩

theorem mono (h : Cost D a p) (hd : 1 ≤ D) (hab : a ≤ b) : Cost D b p := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
  intro m
  rw [pow_add,mul_pow]
  exact (h m).widen _ (Nat.mul_le_mul_left _ (le_self_pow₀ (one_le_pow₀ hd) (by decide)))

theorem raise {x : ℚ} (hx : ScaledCoeff (D^n) (D * (D^n)^2) x) :
    ScaledCoeff (D^(n+1)) ((D^(n+1))^2) x := by
  rw [pow_succ]
  exact hx.widen _ (by exact le_of_eq (by ring))

theorem add (h : Cost D n p) (h' : Cost D n q) (hd : 2 ≤ D) :
    Cost D (n+1) (p+q) := by
  intro m
  obtain ⟨z,hz,ha⟩ := h m
  obtain ⟨w,hw,hb⟩ := h' m
  apply raise
  change ScaledCoeff _ _ (p.coeff m + q.coeff m)
  refine ⟨z+w,by rw [mul_add,hz,hw,Int.cast_add],?_⟩
  exact (Int.natAbs_add_le ..).trans ((add_le_add ha hb).trans
    ((two_mul _).symm.le.trans (Nat.mul_le_mul_right _ hd)))

theorem sub (h : Cost D n p) (h' : Cost D n q) (hd : 2 ≤ D) :
    Cost D (n+1) (p-q) := by rw [sub_eq_add_neg]; exact h.add h'.neg hd

theorem sum {ι : Type} {S : Finset ι} {f : ι → MvPolynomial σ ℚ}
    (hs : S.card ≤ D) (hf : ∀ i ∈ S, Cost D n (f i)) : Cost D (n+1) (∑ i ∈ S, f i) := by
  intro m
  rw [coeff_sum]
  exact raise (ScaledCoeff.sum hs (fun i hi => hf i hi m))

theorem mul (h : Cost D a p) (h' : Cost D b q) (hp : p.support.card ≤ D) :
    Cost D (a+b+1) (p*q) := by
  intro m
  apply raise
  rw [pow_add,mul_pow,← mul_assoc]
  exact ScaledPoly.mul h h' hp m

theorem height (h : Cost D n p) (hd : 1 ≤ D) {B : ℕ} (hb : (D^n)^2 ≤ B) : HeightAt B p := by
  intro m
  obtain ⟨h₁,h₂⟩ := (h m).size (one_le_pow₀ hd)
  exact ⟨h₁.trans hb,h₂.trans ((le_self_pow₀ (one_le_pow₀ hd) (by decide)).trans hb)⟩

end Cost

end SarnakK.Hecke.CoordinateInverse.Lie
