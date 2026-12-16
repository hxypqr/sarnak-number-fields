module

public import SarnakK.RaisingBridgeMarkPrime
public import SarnakK.MarkedJensen
public import SarnakK.IdealMoment
public import SarnakK.OrdinaryRows

/-!
# The ordered mark as a probability mixture of ideal marks

The tuple is an arbitrary function from a finite interval into the
label set. Repeated entries raise the exponent of that prime in
the ideal. Its coefficient is still the product probability.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

namespace Ordered

variable {P : Finset (𝓞 K)} {J : ℕ}

def tupleIdeal (a : Fin J → ↥P) : Ideal (𝓞 K) := ∏ j, principalRow P (a j)

def coeff (a : Fin J → ↥P) : ℝ := ∏ j, primeWeight P (a j).val

def hit (I : Ideal (𝓞 K)) (n : 𝓞 K) : ℝ :=
  if n ∈ I then (Ideal.absNorm I : ℝ) else 0

theorem coeff_nonneg (a : Fin J → ↥P) : 0 ≤ coeff a :=
  Finset.prod_nonneg fun _ _ => primeWeight_nonneg _ _

theorem coeff_sum (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (J : ℕ) :
    ∑ a : Fin J → ↥P, coeff a = 1 := by
  have h : (∑ x : ↥P, primeWeight P x.val) = 1 := by
    rw [Finset.sum_coe_sort P (primeWeight P)]
    exact primeWeight_sum hne hp
  simpa only [coeff,h,Finset.prod_const_one] using
    (Fintype.prod_sum (fun _ : Fin J => fun x : ↥P => primeWeight P x.val)).symm

theorem norm_succ (P : Finset (𝓞 K)) (J : ℕ) (n : 𝓞 K) :
    ‖orderedMass P (J+1) n‖ =
      ∑ p ∈ P, if p ∣ n then ‖orderedMass P J (quotient p n)‖ / realMass P else 0 := by
  apply Complex.ofReal_injective
  rw [orderedMass_norm_cast,orderedMass,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split <;> simp only [Complex.ofReal_div,orderedMass_norm_cast,realMass_cast,Complex.ofReal_zero]

theorem hit_cons (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (p : ↥P) (I : Ideal (𝓞 K)) (n : 𝓞 K) :
    primeWeight P p.val * hit (principalRow P p * I) n =
      if p.val ∣ n then hit I (quotient p.val n) / realMass P else 0 := by
  have h := hp _ p.property
  have hz := (prime_sign h).1
  have ha : 0 < OrdinaryLaw.mass p.val := OrdinaryLaw.mass_pos hz
  have hm := realMass_pos (show P.Nonempty from ⟨_,p.property⟩) hp
  unfold hit principalRow
  by_cases hd : p.val ∣ n
  · obtain ⟨m,rfl⟩ := hd
    have he : p.val*m ∈ Ideal.span {p.val} * I ↔ m ∈ I := by
      rw [Ideal.mem_span_singleton_mul]
      exact ⟨fun ⟨b,hb,hb'⟩ => mul_left_cancel₀ hz hb' ▸ hb,fun h' => ⟨m,h',rfl⟩⟩
    rw [ite_eq_left (dvd_mul_right _ _),quotient_mul hz,he]
    split
    · rw [map_mul,Nat.cast_mul,primeWeight]
      change _ * (OrdinaryLaw.mass p.val * _) = _
      field_simp
    simp
  · have hn : n ∉ Ideal.span {p.val} * I := by
      intro he
      obtain ⟨m,_,he⟩ := Ideal.mem_span_singleton_mul.mp he
      exact hd ⟨m,he.symm⟩
    simp [hn,hd]

theorem expansion (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (J : ℕ) (n : 𝓞 K) :
    ‖orderedMass P J n‖ =
      ∑ a : Fin J → ↥P, coeff a * hit (tupleIdeal a) n := by
  induction J generalizing n with
  | zero =>
    simp [orderedMass,coeff,tupleIdeal,hit,Ideal.one_eq_top]
  | succ J ih =>
    calc
      _ = ∑ p : ↥P, ∑ a : Fin J → ↥P, primeWeight P p.val * coeff a *
          hit (principalRow P p * tupleIdeal a) n := by
        rw [norm_succ,← Finset.sum_attach P]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hd : p.val ∣ n
        · rw [ite_eq_left hd,ih,Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_right_comm (primeWeight P p.val),hit_cons hp,ite_eq_left hd]
          ring
        rw [ite_eq_right hd]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [mul_right_comm (primeWeight P p.val),hit_cons hp,ite_eq_right hd,zero_mul]
      _ = ∑ b : ↥P × (Fin J → ↥P), primeWeight P b.1.val * coeff b.2 *
          hit (principalRow P b.1 * tupleIdeal b.2) n := by rw [Fintype.sum_prod_type]
      _ = _ := by
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (J+1) => ↥P)) _ _ ?_
        rintro ⟨p,a⟩
        change _ = coeff (Fin.cons p a) * hit (tupleIdeal (Fin.cons p a)) n
        simp only [coeff,tupleIdeal,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

end Ordered
end SarnakK.PrimeTransfer
