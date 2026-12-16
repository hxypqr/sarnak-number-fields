module

public import SarnakK.RaisingBridgeHorizontalForm

/-!
# Clearing rational horizontal polynomials

The input may be any additive function of the group. A single nonzero
real multiplier clearing its polynomial coefficients suffices. For
rational coordinates the multiplier is an explicitly bounded integer.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open MvPolynomial

namespace PolySize

variable {ι : Type} {s D : ℕ} {P : MvPolynomial ι ℚ}

def denominator (P : MvPolynomial ι ℚ) := ∏ m ∈ P.support, (P.coeff m).den

theorem denominator_pos (P : MvPolynomial ι ℚ) : 0 < denominator P :=
  Finset.prod_pos fun _ _ => Rat.den_pos _

theorem denominator_bound [Fintype ι] (h : PolySize s D P) (hd : 0 < D) :
    denominator P ≤ D^((s+1)^Fintype.card ι) := by
  unfold denominator
  exact (Finset.prod_le_prod (fun m _ => h.den m)).trans
    (by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hd h.support_card)

theorem clear_coeff (h : PolySize s D P) (m : ι →₀ ℕ) :
    ∃ z : ℤ, z.natAbs ≤ denominator P * D ∧
      (z:ℝ) = denominator P * algebraMap ℚ ℝ (P.coeff m) := by
  by_cases hm : m ∈ P.support
  · let q := P.coeff m
    have hd : q.den ∣ denominator P :=
      Finset.dvd_prod_of_mem (fun m => (P.coeff m).den) hm
    let n := denominator P / q.den
    refine ⟨(n:ℤ)*q.num,?_,?_⟩
    · rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.div_le_self _ _) (h.num m)
    have he : (n:ℚ) * q.num = (denominator P:ℚ) * q := by
      rw [← q.den_mul_eq_num,← mul_assoc,← Nat.cast_mul,show n*q.den = _ from Nat.div_mul_cancel hd]
    simpa only [map_mul,map_natCast,map_intCast,Int.cast_mul,Int.cast_natCast] using
      congrArg (algebraMap ℚ ℝ) he
  have hz : P.coeff m = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hm)
  exact ⟨0,by simp,by simp [hz]⟩

end PolySize

namespace HorizontalForm

variable {p : Presentation} {M : Realization p} {s D : ℕ}

theorem scaled {χ : M.G → ℝ} (ha : ∀ x y, χ (x*y) = χ x + χ y)
    (hn : ∃ x, χ x ≠ 0) {P : MvPolynomial (Fin p.dim) ℝ} (hd : P.totalDegree ≤ s)
    (he : ∀ x, χ x = eval (M.law.coord x) P)
    {c : ℝ} (hc : c ≠ 0) (hi : ∀ m, ∃ z : ℤ, z.natAbs ≤ D ∧ (z:ℝ) = c * P.coeff m) :
    ∃ w : HorizontalForm M s D, ∀ x, w.value x = c * χ x := by
  choose z hz h using hi
  let Q := ∑ m ∈ P.support, monomial m (z m)
  have hh (m) : Q.coeff m = if m ∈ P.support then z m else 0 := by
    unfold Q
    rw [coeff_sum]
    simp [coeff_monomial]
  have hq : Q.support ⊆ P.support := by
    intro m hm
    by_contra he'
    exact mem_support_iff.mp hm (by rw [hh,ite_eq_right he'])
  have hmap : MvPolynomial.map (Int.castRingHom ℝ) Q = C c * P := by
    ext m
    rw [coeff_map,hh,coeff_C_mul]
    by_cases hm : m ∈ P.support
    · rw [ite_eq_left hm]; exact h m
    rw [ite_eq_right hm,map_zero,show P.coeff m = 0 from not_ne_iff.mp (mt mem_support_iff.mpr hm),
      mul_zero]
  have he' (x) : eval₂Hom (Int.castRingHom ℝ) (M.law.coord x) Q = c * χ x := by
    change Q.eval₂ (Int.castRingHom ℝ) (M.law.coord x) = _
    rw [he,← eval_map,hmap,map_mul,eval_C]
  have hnz : Q ≠ 0 := by
    obtain ⟨x,hx⟩ := hn
    intro h0
    exact (mul_ne_zero hc hx) ((he' x).symm.trans (by rw [h0,map_zero]))
  have hdeg : Q.totalDegree ≤ s :=
    Finset.sup_le fun _ hm => (le_totalDegree (hq hm)).trans hd
  have ht (m) : (Q.coeff m).natAbs ≤ D := by
    rw [hh]
    split
    · exact hz _
    simp
  have hadd (x y) : eval₂Hom (Int.castRingHom ℝ) (M.law.coord (x*y)) Q =
      eval₂Hom (Int.castRingHom ℝ) (M.law.coord x) Q +
      eval₂Hom (Int.castRingHom ℝ) (M.law.coord y) Q := by rw [he',he',he',ha,mul_add]
  refine ⟨⟨Q,hdeg,ht,hnz,hadd⟩,fun x => ?_⟩
  change eval (M.law.coord x) (MvPolynomial.map (Int.castRingHom ℝ) Q) = _
  rw [hmap,map_mul,eval_C,he]

def clearExponent (r s : ℕ) := (s+1)^r+1

theorem rational {χ : M.G → ℝ} (ha : ∀ x y, χ (x*y) = χ x + χ y)
    (hn : ∃ x, χ x ≠ 0) {P : MvPolynomial (Fin p.dim) ℚ} (h : PolySize s D P)
    (he : ∀ x, χ x = P.eval₂ (algebraMap ℚ ℝ) (M.law.coord x)) (hd : 0 < D) :
    ∃ (b : ℕ) (w : HorizontalForm M s (D^clearExponent p.dim s)),
      0 < b ∧ b ≤ D^((s+1)^p.dim) ∧ ∀ x, w.value x = b * χ x := by
  let b := PolySize.denominator P
  have hp : 0 < b := PolySize.denominator_pos _
  have hb : b ≤ D^((s+1)^p.dim) := by simpa using h.denominator_bound hd
  let Q := MvPolynomial.map (algebraMap ℚ ℝ) P
  have hQ : Q.totalDegree ≤ s := Finset.sup_le fun _ hm =>
    (le_totalDegree (support_map_subset _ _ hm)).trans h.degree
  have hv (x) : χ x = eval (M.law.coord x) Q := (he x).trans (eval₂_eq_eval_map _ _ _)
  have hi (m) : ∃ z : ℤ, z.natAbs ≤ D^clearExponent p.dim s ∧ (z:ℝ) = b * Q.coeff m := by
    obtain ⟨z,hz,he⟩ := h.clear_coeff m
    refine ⟨z,hz.trans ?_,?_⟩
    · rw [clearExponent,pow_succ]
      exact Nat.mul_le_mul_right _ hb
    simp only [Q,coeff_map]
    exact he
  obtain ⟨w,hw⟩ := scaled ha hn hQ hv (Nat.cast_ne_zero.mpr hp.ne') hi
  exact ⟨b,w,hp,hb,hw⟩

end HorizontalForm
end SarnakK.PrimeTransfer
