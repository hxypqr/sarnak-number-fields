module

public import SarnakK.Dilation
public import SarnakK.PrimeTransfer

/-!
# The K-indexed process and its multiplicative action

Exterior prediction uses all shifts in the field, since dividing a
shift by a prime element need not give an integral shift. We use zero
at zero for exact identities. On any fixed cylinder this convention
affects at most one starting point per coordinate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

theorem fraction (r : K) : ∃ a b : 𝓞 K, b ≠ 0 ∧ (a : K) / (b : K) = r := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (𝓞 K) r
  exact ⟨a,b,nonZeroDivisors.ne_zero hb,he⟩

/-- An inverse has the same sign as its denominator. -/
def sign (r : K) : ℝ :=
  weight .liouville (fraction r).choose *
    weight .liouville (fraction r).choose_spec.choose

theorem sign_div (a b : 𝓞 K) (hb : b ≠ 0) :
    sign ((a : K) / (b : K)) = weight .liouville a * weight .liouville b := by
  let r := (a : K) / (b : K)
  let x := (fraction r).choose
  let y := (fraction r).choose_spec.choose
  have hy : y ≠ 0 := (fraction r).choose_spec.choose_spec.1
  have he : (x : K) / (y : K) = (a : K) / (b : K) := (fraction r).choose_spec.choose_spec.2
  have hxy : x * b = a * y := by
    apply NumberField.RingOfIntegers.coe_injective
    have hy' : (y : K) ≠ 0 := by exact_mod_cast hy
    have hb' : (b : K) ≠ 0 := by exact_mod_cast hb
    exact (div_eq_div_iff hy' hb').mp he
  have hh := congrArg (weight .liouville) hxy
  rw [liouville_mul, liouville_mul] at hh
  change weight .liouville x * weight .liouville y = _
  calc
    _ = weight .liouville x * weight .liouville b *
        weight .liouville y * weight .liouville b := by
      conv_lhs => rw [← mul_one (weight .liouville x * _), ← liouville_sign_mul hb]
      ring
    _ = _ := by rw [hh, mul_assoc (weight .liouville a), liouville_sign_mul hy, mul_one]

@[simp] theorem sign_integral (a : 𝓞 K) : sign (a : K) = weight .liouville a := by
  simpa using sign_div a 1 one_ne_zero

theorem sign_mul (x y : K) : sign (x * y) = sign x * sign y := by
  obtain ⟨a,b,hb,rfl⟩ := fraction x
  obtain ⟨c,d,hd,rfl⟩ := fraction y
  rw [sign_div a b hb, sign_div c d hd, div_mul_div_comm]
  have h := sign_div (a*c) (b*d) (mul_ne_zero hb hd)
  rw [liouville_mul, liouville_mul] at h
  exact h.trans (by ring)

theorem sign_square {x : K} (hx : x ≠ 0) : sign x * sign x = 1 := by
  obtain ⟨a,b,hb,rfl⟩ := fraction x
  have ha : a ≠ 0 := by intro h; simp [h] at hx
  rw [sign_div _ _ hb, mul_mul_mul_comm, liouville_sign_mul ha, liouville_sign_mul hb, one_mul]

def orbit (n : 𝓞 K) (r : K) := sign ((n : K) + r)
def translate (i : 𝓞 K) (X : K → ℝ) (r : K) := X (r + i)
def dilate (a : 𝓞 K) (X : K → ℝ) (r : K) := weight .liouville a * X (r / a)

theorem orbit_translate (n i : 𝓞 K) : orbit (n+i) = translate i (orbit n) := by
  funext r
  change sign ((n : K) + i + r) = sign ((n : K) + (r + i))
  rw [add_assoc, add_comm (i : K)]

theorem orbit_dilate {a : 𝓞 K} (ha : a ≠ 0) (n : 𝓞 K) :
    orbit (a*n) = dilate a (orbit n) := by
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
  funext r
  change sign ((a : K) * n + r) = weight .liouville a * sign ((n : K) + r / a)
  rw [← sign_integral a, ← sign_mul, mul_add, mul_div_cancel₀ _ ha']

theorem dilate_translate {a : 𝓞 K} (ha : a ≠ 0) (i : 𝓞 K) (X : K → ℝ) :
    dilate a (translate i X) = translate (a*i) (dilate a X) := by
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
  funext r
  change weight .liouville a * X (r / a + i) =
    weight .liouville a * X ((r + (a : K) * i) / a)
  rw [add_div, mul_div_cancel_left₀ _ ha']

theorem dilate_mul (a b : 𝓞 K) (X : K → ℝ) :
    dilate a (dilate b X) = dilate (a*b) X := by
  funext r
  change weight .liouville a * (weight .liouville b * X (r / a / b)) =
    weight .liouville (a * b) * X (r / ((a : K) * b))
  rw [liouville_mul, mul_assoc, show r / (a : K) / b = r / ((a : K) * b) by
    simp [div_eq_mul_inv, mul_comm, mul_assoc]]

omit [NumberField K] in
/-- The sign convention at zero only changes a finite list of starts. -/
theorem exceptional_count (S : Finset (𝓞 K)) (E : Finset K) :
    (S.filter (fun n : 𝓞 K => ∃ r ∈ E, (n : K) + r = 0)).card ≤ E.card := by
  refine Finset.card_le_card_of_injOn (fun n : 𝓞 K => -(n : K)) ?_ ?_
  · intro n hn
    obtain ⟨_, r, hr, he⟩ := Finset.mem_filter.mp hn
    have hh : -(n : K) = r := by linear_combination -he
    change -(n : K) ∈ E
    rw [hh]
    exact hr
  · exact (neg_injective.comp NumberField.RingOfIntegers.coe_injective).injOn

end SarnakK.OrdinaryLaw
