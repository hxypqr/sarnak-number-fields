module

public import SarnakK.Arithmetic

/-!
# Pairwise independence of the forms in prime replacement

For any fixed finite list of distinct slopes, all differences become units
modulo a sufficiently large rational prime. This does not require that the
prime stay prime in the number field. The linear changes of variables below
work over a commutative ring with zero divisors.
-/

@[expose] public section
noncomputable section

namespace SarnakK

open Filter
open scoped NumberField Classical

section Forms
variable {R : Type} [CommRing R]

def slopeForm (a : R) (z : R × R) := z.1 + a * z.2

theorem pair_bijective {a b : R} (hab : IsUnit (a-b)) :
    Function.Bijective (fun z : R × R => (slopeForm a z, slopeForm b z)) := by
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv'.mp hab
  let f := fun z : R × R => (slopeForm a z, slopeForm b z)
  let g := fun p : R × R => (p.1 - a * (d * (p.1 - p.2)), d * (p.1 - p.2))
  have hl : Function.LeftInverse g f := by
    rintro ⟨x,y⟩
    have h : d * ((x + a*y) - (x + b*y)) = y := by
      calc
        _ = (d * (a-b)) * y := by ring
        _ = y := by rw [hd,one_mul]
    simp only [f,g,slopeForm,h,add_sub_cancel_right]
  have hr : Function.RightInverse g f := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · change x - a * (d * (x-y)) + a * (d * (x-y)) = x
      ring
    · change x - a * (d * (x-y)) + b * (d * (x-y)) = y
      calc
        _ = x - (d * (a-b)) * (x-y) := by ring
        _ = y := by rw [hd,one_mul]; ring
  exact ⟨hl.injective, hr.surjective⟩

theorem vertical_bijective (a : R) :
    Function.Bijective (fun z : R × R => (z.2, slopeForm a z)) := by
  let f := fun z : R × R => (z.2, slopeForm a z)
  let g := fun p : R × R => (p.2 - a * p.1, p.1)
  have hl : Function.LeftInverse g f := by
    rintro ⟨x,y⟩
    simp [f,g,slopeForm]
  have hr : Function.RightInverse g f := by
    rintro ⟨x,y⟩
    simp [f,g,slopeForm]
  exact ⟨hl.injective,hr.surjective⟩

omit [CommRing R] in
theorem independent_sum [Fintype R] (u v : R × R → R)
    (h : Function.Bijective (fun z => (u z,v z))) (F G : R → ℂ) :
    (∑ z : R × R, F (u z) * G (v z)) = (∑ x, F x) * (∑ y, G y) := by
  calc
    _ = ∑ z : R × R, F z.1 * G z.2 := h.sum_comp (fun z => F z.1 * G z.2)
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul]; simp only [Finset.mul_sum]

end Forms

variable {K : Type} [Field K] [NumberField K]

abbrev ModRing (K : Type) [Field K] [NumberField K] (q : ℕ) :=
  𝓞 K ⧸ Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))

abbrev reduceMod (K : Type) [Field K] [NumberField K] (q : ℕ) : 𝓞 K →+* ModRing K q :=
  Ideal.Quotient.mk _

lemma modRing_finite (K : Type) [Field K] [NumberField K] {q : ℕ} (hq : 0 < q) :
    Finite (ModRing K q) := by
  apply (Ideal.absNorm_ne_zero_iff _).mp
  rw [Ideal.absNorm_span_natCast]
  exact pow_ne_zero _ hq.ne'

/-- Bézout applied to the absolute norm supplies the inverse. -/
theorem isUnit_reduceMod {x : 𝓞 K} (hx : x ≠ 0) {q : ℕ} (hq : q.Prime)
    (hlarge : Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K))) < q) :
    IsUnit (reduceMod K q x) := by
  let m := Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K)))
  have hm : m ≠ 0 := by
    unfold m
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx
  have hc := Nat.coprime_of_lt_prime hm hlarge hq
  have hbez := Nat.gcd_eq_gcd_ab q m
  rw [hc.gcd_eq_one] at hbez
  have hz : (q : ModRing K q) = 0 := by
    rw [← map_natCast (reduceMod K q)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have he := congrArg (fun z : ℤ => (z : ModRing K q)) hbez
  push_cast at he
  rw [hz,zero_mul,zero_add] at he
  have hd : reduceMod K q x ∣ (m : ModRing K q) := by
    rw [← map_natCast (reduceMod K q)]
    apply map_dvd
    exact Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  exact isUnit_of_dvd_unit hd (isUnit_iff_exists_inv.mpr ⟨_, he.symm⟩)

/-- All pairs are independent simultaneously beyond one finite threshold. -/
theorem eventually_pair_forms {ι : Type} (s : Finset ι) (a : ι → 𝓞 K)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ≠ a j) :
    ∀ᶠ q : ℕ in atTop, q.Prime →
      (∀ i ∈ s, Function.Bijective (fun z : ModRing K q × ModRing K q =>
        (z.2, slopeForm (reduceMod K q (a i)) z))) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        IsUnit (reduceMod K q (a i) - reduceMod K q (a j)) ∧
        Function.Bijective (fun z : ModRing K q × ModRing K q =>
          (slopeForm (reduceMod K q (a i)) z, slopeForm (reduceMod K q (a j)) z))) := by
  let m (i j : ι) := Ideal.absNorm (Ideal.span ({a i - a j} : Set (𝓞 K)))
  have hb : ∀ᶠ q : ℕ in atTop, ∀ i ∈ s, ∀ j ∈ s, m i j < q :=
    (eventually_all_finset s).mpr fun i _ =>
      (eventually_all_finset s).mpr fun j _ => eventually_gt_atTop (m i j)
  filter_upwards [hb] with q hq
  intro hp
  refine ⟨fun i _ => vertical_bijective _, fun i hi j hj hij => ?_⟩
  have hu := isUnit_reduceMod (sub_ne_zero.mpr (ha i hi j hj hij)) hp (hq i hi j hj)
  rw [map_sub] at hu
  exact ⟨hu, pair_bijective hu⟩

end SarnakK
