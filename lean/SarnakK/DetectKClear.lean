module

public import SarnakK.MarkWaveCentralDetection
public import SarnakK.RaisingBridgeVerticalIntegral
public import SarnakK.RaisingBridgeMixedMultiple
public import SarnakK.RaisingBridgePowerHeight
public import SarnakK.MarkWaveScaledFlag

/-!
# Clearing the coordinate laws of a central factorization problem

The product of the actual coefficient denominators is polynomial in
the height for fixed degree and rank. Include the lattice index once.
The cube of this common multiple gives an exact integral subgroup,
even if the original lattice is only commensurate with the grid.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Lifting MvPolynomial
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M r b : ℕ}

def clearExponent (r s : ℕ) := 1 + r * ((s+1)^r + (s+1)^(r+r))

def coeffProduct {ι : Type} (p : MvPolynomial ι ℚ) :=
  ∏ a ∈ p.support, (p.coeff a).den

theorem coeffProduct_pos {ι : Type} (p : MvPolynomial ι ℚ) :
    0 < coeffProduct p := Finset.prod_pos fun _ _ => Rat.den_pos _

theorem coeffProduct_dvd {ι : Type} (p : MvPolynomial ι ℚ) (a) (ha : a ∈ p.support) :
    (p.coeff a).den ∣ coeffProduct p :=
  Finset.dvd_prod_of_mem (fun a => (p.coeff a).den) ha

theorem coeffProduct_le {ι : Type} [Fintype ι] {p : MvPolynomial ι ℚ}
    (hp : PolySize s M p) (hr : Fintype.card ι ≤ r) (hM : 0 < M) :
    coeffProduct p ≤ M^((s+1)^r) := by
  calc
    _ ≤ ∏ _ ∈ p.support, M := Finset.prod_le_prod (fun a _ => hp.den a)
    _ ≤ _ := by
      rw [Finset.prod_const]
      exact Nat.pow_le_pow_right hM (hp.support_card.trans (Nat.pow_le_pow_right (by omega) hr))

structure Clearing (X : PolynomialSpace e) (b : ℕ) : Prop where
  pos : 0 < b
  zero : X.coord 1 = 0
  inside : ∀ x, (∀ i, IntegerMultiple b (X.coord x i)) → x ∈ X.lattice
  inv : ∀ i, ∃ p : MvPolynomial X.I ℚ, coeffProduct p ∣ b ∧
    ∀ x, X.coord (x⁻¹) i = p.eval₂ (algebraMap ℚ ℝ) (X.coord x)
  mul : ∀ i, ∃ p : MvPolynomial (X.I ⊕ X.I) ℚ, coeffProduct p ∣ b ∧
    ∀ x y, X.coord (x*y) i = p.eval₂ (algebraMap ℚ ℝ) (Sum.elim (X.coord x) (X.coord y))

theorem CentralData.clear (A : X.CentralData s M) (hr : Fintype.card X.I ≤ r) :
    ∃ b ≤ M^(clearExponent r s), Clearing X b := by
  obtain ⟨m,hm,hm',h⟩ := A.lattice
  have hM := hm'.trans_le hm
  choose p hp ep using fun i => (A.law.formula i).1
  choose q hq eq using fun i => (A.law.formula i).2
  let f i := coeffProduct (p i) * coeffProduct (q i)
  let D := (s+1)^r + (s+1)^(r+r)
  have hf (i) : f i ≤ M^D := by
    unfold D
    rw [pow_add]
    exact Nat.mul_le_mul (coeffProduct_le (hp i) hr hM)
      (coeffProduct_le (hq i) (by rw [Fintype.card_sum]; omega) hM)
  have hd (i) : f i ∣ m * ∏ j, f j :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) m
  refine ⟨m * ∏ i, f i,?_,?_,A.law.zero,?_,?_,?_⟩
  · rw [clearExponent,pow_add,pow_one,mul_comm r, pow_mul]
    refine Nat.mul_le_mul hm ?_
    calc
      _ ≤ ∏ _ : X.I, M^D := Finset.prod_le_prod (fun i _ => hf i)
      _ ≤ _ := by
        rw [Finset.prod_const,Finset.card_univ]
        exact Nat.pow_le_pow_right (pow_pos hM _) hr
  · exact Nat.mul_pos hm' (Finset.prod_pos fun _ _ =>
      Nat.mul_pos (coeffProduct_pos _) (coeffProduct_pos _))
  · exact fun x hx => h.multiples x (fun i => (hx i).weaken (dvd_mul_right _ _))
  · exact fun i => ⟨p i,(dvd_mul_right _ _).trans (hd i),ep i⟩
  exact fun i => ⟨q i,(dvd_mul_left _ _).trans (hd i),eq i⟩

namespace Clearing

def point (X : PolynomialSpace e) (b : ℕ) (x : X.G) :=
  ∀ i, IntegerMultiple (b^3) (X.coord x i)

variable (h : Clearing X b) {x y : X.G}

include h in
theorem correction (hx : ∀ i, IntegerMultiple (b^2) (X.coord x i))
    (hy : ∀ i, IntegerMultiple (b^2) (X.coord y i)) (i : X.I) :
    IntegerMultiple (b^3) (X.coord (x*y) i - X.coord x i - X.coord y i) := by
  obtain ⟨p,hp,he⟩ := h.mul i
  have hh := IntegerMultiple.mixed p (fun a ha => (coeffProduct_dvd p a ha).trans hp)
    (show b*b^3 ∣ (b^2)^2 by apply dvd_of_eq; ring) hx hy
  dsimp only at hh
  rw [← h.zero,← he,← he,← he,← he,one_mul,mul_one,one_mul,h.zero,Pi.zero_apply,sub_zero] at hh
  exact hh

theorem lower (hx : point X b x) (i : X.I) : IntegerMultiple (b^2) (X.coord x i) :=
  (hx i).weaken (pow_dvd_pow _ (by decide))

include h in
theorem mul_point (hx : point X b x) (hy : point X b y) : point X b (x*y) := by
  intro i
  simpa only [sub_add_cancel] using ((h.correction (lower hx) (lower hy) i).add (hy i)).add (hx i)

include h in
theorem inv_point (hx : point X b x) : point X b x⁻¹ := by
  have hi (i) : IntegerMultiple (b^2) (X.coord x⁻¹ i) := by
    obtain ⟨p,hp,he⟩ := h.inv i
    have hh := IntegerMultiple.rational_difference p
      (fun a ha => (coeffProduct_dvd p a ha).trans hp) (m := b^2) (x := X.coord x)
      (fun i => by rw [← pow_succ']; exact hx i)
    rw [← h.zero,← he,← he,inv_one,h.zero,Pi.zero_apply,sub_zero] at hh
    exact hh
  intro i
  have hh := h.correction (lower hx) hi i
  rw [mul_inv_cancel,h.zero,Pi.zero_apply,zero_sub] at hh
  simpa only [neg_sub,sub_neg_eq_add,add_sub_cancel_right] using hh.neg.sub (hx i)

def grid : Subgroup X.G where
  carrier := {x | point X b x}
  one_mem' := by
    intro i
    rw [h.zero,Pi.zero_apply]
    exact IntegerMultiple.zero _
  mul_mem' := h.mul_point
  inv_mem' := h.inv_point

theorem grid_le : h.grid ≤ X.lattice := fun x hx =>
  h.inside x fun i => ((show point X b x from hx) i).weaken (dvd_pow_self _ (by decide))

end Clearing
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
