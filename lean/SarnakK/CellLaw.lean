module

public import SarnakK.ProductAverage
public import SarnakK.Resample

/-!
# The two labels in a prime cell

A label has a finite residue alphabet of size greater than one. A hit
can require any specified residue, so the same identities cover a fixed
translate of the divisibility event. The uniform product measure is the
finite CRT model. In particular no equality of ideal norms is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped BigOperators Classical

variable {I : Type} {Z : I → Type} [∀ i, Fintype (Z i)] (a : ∀ i, Z i)

def hit (i : I) (x : Z i) : ℝ :=
  if x = a i then Fintype.card (Z i) else 0

def miss (i : I) (x : Z i) : ℝ :=
  (1 - (if x = a i then 1 else 0)) / (1 - (Fintype.card (Z i) : ℝ)⁻¹)

variable [DecidableEq I]

def uFactor (r s i : I) (x : Z i) : ℝ :=
  if i = r then 1 else if i = s then hit a i x else miss a i x

def eFactor (r s i : I) (x : Z i) : ℝ :=
  if i = r ∨ i = s then hit a i x else miss a i x

variable [Fintype I]

def second (r s : I) (z : ∀ i, Z i) : ℝ :=
  ∏ i, uFactor a r s i (z i)

def pair (r s : I) (z : ∀ i, Z i) : ℝ :=
  ∏ i, eFactor a r s i (z i)

def U (r : I) (z : ∀ i, Z i) : ℝ :=
  𝔼 s ∈ Finset.univ.erase r, second a r s z

def first (r : I) (z : ∀ i, Z i) : ℝ :=
  hit a r (z r) * U a r z

def L (z : ∀ i, Z i) : ℝ := 𝔼 r, first a r z

theorem second_formula {r s : I} (hs : s ≠ r) (z : ∀ i, Z i) :
    second a r s z = hit a s (z s) *
      ∏ i ∈ (Finset.univ.erase r).erase s, miss a i (z i) := by
  let f := fun i => uFactor a r s i (z i)
  have hm : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩
  change (∏ i, f i) = _
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ r), ← Finset.mul_prod_erase _ f hm,
    show f r = 1 by simp [f, uFactor], one_mul, show f s = hit a s (z s) by simp [f, uFactor, hs]]
  refine congrArg (hit a s (z s) * ·) (Finset.prod_congr rfl fun i hi => ?_)
  obtain ⟨his, hi⟩ := Finset.mem_erase.mp hi
  simp [f, uFactor, his, (Finset.mem_erase.mp hi).1]

theorem pair_eq (r s : I) (z : ∀ i, Z i) :
    pair a r s z = hit a r (z r) * second a r s z := by
  let f := fun i => uFactor a r s i (z i)
  let g := fun i => eFactor a r s i (z i)
  change (∏ i, g i) = hit a r (z r) * ∏ i, f i
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ r),
    ← Finset.mul_prod_erase _ g (Finset.mem_univ r),
    show f r = 1 by simp [f, uFactor], one_mul, show g r = hit a r (z r) by simp [g, eFactor]]
  refine congrArg (hit a r (z r) * ·) (Finset.prod_congr rfl fun i hi => ?_)
  simp [f, g, uFactor, eFactor, (Finset.mem_erase.mp hi).1]

theorem pair_swap (r s : I) (z : ∀ i, Z i) : pair a r s z = pair a s r z := by
  unfold pair
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eFactor, or_comm]

theorem first_eq (r : I) (z : ∀ i, Z i) :
    first a r z = 𝔼 s ∈ Finset.univ.erase r, pair a r s z := by
  simp only [first, U, Finset.mul_expect, pair_eq]

/-- Once the first prime is fixed, two different choices of the
second are incompatible, including when the first does not hit. -/
theorem second_unique {r s t : I} (hs : s ≠ r) (z : ∀ i, Z i)
    (h : second a r s z ≠ 0) (h' : second a r t z ≠ 0) : s = t := by
  unfold second at h h'
  have hv := Finset.prod_ne_zero_iff.mp h s (Finset.mem_univ _)
  have hw := Finset.prod_ne_zero_iff.mp h' s (Finset.mem_univ _)
  by_contra hst
  by_cases hx : z s = a s
  · simp [uFactor, hs, hst, miss, hx] at hw
  · simp [uFactor, hs, hit, hx] at hv

private theorem erase_ne [Nontrivial I] (r : I) : (Finset.univ.erase r).Nonempty := by
  obtain ⟨s, hs⟩ := exists_ne r
  exact ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩⟩

/-- The exclusion law forgets the first coordinate completely. -/
theorem U_congr (r : I) (z w : ∀ i, Z i)
    (h : ∀ i, i ≠ r → (z i = a i ↔ w i = a i)) : U a r z = U a r w := by
  unfold U
  refine Finset.expect_congr rfl fun s _ => ?_
  unfold second
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = r
  · simp only [uFactor, ite_eq_left hi]
  by_cases hx : z i = a i
  · simp only [uFactor, hit, miss, ite_eq_left hx, ite_eq_left ((h i hi).mp hx)]
  · simp only [uFactor, hit, miss, ite_eq_right hx, ite_eq_right (mt (h i hi).mpr hx)]

theorem U_update (r : I) (z : ∀ i, Z i) (x : Z r) :
    U a r (Function.update z r x) = U a r z :=
  U_congr a r _ _ fun _ hi => by rw [Function.update_of_ne hi]

/-- A multiplier can vanish at the chosen prime. Its other cell
residues need only be units in their respective quotient rings. -/
theorem U_mul_invariance [∀ i, CommRing (Z i)] (r : I) (t z : ∀ i, Z i)
    (h : ∀ i, i ≠ r → IsUnit (t i)) :
    U (fun i => (0 : Z i)) r (fun i => t i * z i) = U (fun i => (0 : Z i)) r z :=
  U_congr _ r _ _ fun i hi => (h i hi).mul_right_eq_zero

/-- This applies to the product of all chosen prefix primes and
to any top prime. No condition is imposed at the selected prime. -/
theorem U_coprime {R : Type} [CommRing R] (p : I → Ideal R)
    [∀ i, Fintype (R ⧸ p i)] (r : I) (d : R) (z : ∀ i, R ⧸ p i)
    (hd : ∀ i, i ≠ r → IsCoprime (Ideal.span {d}) (p i)) :
    U (fun i => (0 : R ⧸ p i)) r (fun i => Ideal.Quotient.mk (p i) d * z i) =
      U (fun i => (0 : R ⧸ p i)) r z := by
  refine U_mul_invariance r (fun i => Ideal.Quotient.mk (p i) d) z fun i hi => ?_
  obtain ⟨x, hx, y, hy, h⟩ := Ideal.isCoprime_iff_exists.mp (hd i hi)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
  have he := congrArg (Ideal.Quotient.mk (p i)) h
  rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hy, add_zero, map_one] at he
  exact isUnit_iff_exists_inv.mpr ⟨_, he⟩

/-- Biasing by the first-label hit is equivalent to forcing that
residue. The remaining exclusion weight can be kept unchanged. -/
theorem first_force [∀ i, Nonempty (Z i)] (r : I) (F : (∀ i, Z i) → ℝ) :
    (𝔼 z, first a r z * F z) = 𝔼 z, U a r z * F (Function.update z r (a r)) := by
  rw [← expect_resample (fun z => first a r z * F z) r]
  refine Finset.expect_congr rfl fun z _ => ?_
  have hn : (Fintype.card (Z r) : ℝ) ≠ 0 := by positivity
  simp only [first, Function.update_self, U_update, Fintype.expect_eq_sum_div_card,
    hit, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

theorem L_force [∀ i, Nonempty (Z i)] (F : (∀ i, Z i) → ℝ) :
    (𝔼 z, L a z * F z) = 𝔼 r, 𝔼 z, U a r z * F (Function.update z r (a r)) := by
  simp only [L, Finset.expect_mul]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun r _ => first_force a r F

variable [∀ i, Nontrivial (Z i)]

omit [Fintype I] [DecidableEq I] in
theorem hit_mean (i : I) : (𝔼 x, hit a i x) = 1 := by
  have h : (Fintype.card (Z i) : ℝ) ≠ 0 := by positivity
  rw [Fintype.expect_eq_sum_div_card]
  simp [hit, h]

omit [Fintype I] [DecidableEq I] in
private theorem denom_pos (i : I) : 0 < 1 - (Fintype.card (Z i) : ℝ)⁻¹ := by
  have h : 1 < (Fintype.card (Z i) : ℝ) := by exact_mod_cast Fintype.one_lt_card
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

omit [Fintype I] [DecidableEq I] in
theorem miss_mean (i : I) : (𝔼 x, miss a i x) = 1 := by
  have h : (𝔼 x : Z i, if x = a i then (1 : ℝ) else 0) = (Fintype.card (Z i) : ℝ)⁻¹ := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [one_div]
  unfold miss
  rw [← Finset.expect_div, Finset.expect_sub_distrib, Fintype.expect_const, h,
    div_self (denom_pos (Z := Z) i).ne']

theorem second_mean (r s : I) : (𝔼 z, second a r s z) = 1 := by
  unfold second
  rw [expect_prod_coords (uFactor a r s)]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases h : i = r
  · simp only [uFactor, ite_eq_left h, Fintype.expect_const]
  by_cases h' : i = s
  · simp only [uFactor, ite_eq_right h, ite_eq_left h', hit_mean]
  · simp only [uFactor, ite_eq_right h, ite_eq_right h', miss_mean]

theorem pair_mean (r s : I) : (𝔼 z, pair a r s z) = 1 := by
  unfold pair
  rw [expect_prod_coords (eFactor a r s)]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases h : i = r ∨ i = s
  · simp only [eFactor, ite_eq_left h, hit_mean]
  · simp only [eFactor, ite_eq_right h, miss_mean]

theorem U_mean [Nontrivial I] (r : I) : (𝔼 z, U a r z) = 1 := by
  unfold U
  rw [Finset.expect_comm]
  simp only [second_mean, Finset.expect_const (erase_ne r)]

theorem L_mean [Nontrivial I] : (𝔼 z, L a z) = 1 := by
  unfold L
  rw [Finset.expect_comm]
  have h (r : I) : (𝔼 z, first a r z) = 1 := by
    simp only [first_eq]
    rw [Finset.expect_comm]
    simp only [pair_mean, Finset.expect_const (erase_ne r)]
  simp only [h, Fintype.expect_const]

theorem pair_support (r s : I) (z : ∀ i, Z i) :
    pair a r s z ≠ 0 ↔ ∀ i, (z i = a i ↔ i = r ∨ i = s) := by
  unfold pair
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  have hn : (Fintype.card (Z i) : ℝ) ≠ 0 := by positivity
  by_cases h : i = r ∨ i = s <;> by_cases hx : z i = a i <;>
    simp [eFactor, hit, miss, h, hx, hn, (denom_pos (Z := Z) i).ne']

private theorem first_value {r s : I} (hrs : r ≠ s) (z : ∀ i, Z i)
    (h : ∀ i, z i = a i ↔ i = r ∨ i = s) :
    first a r z = pair a r s z / ((Fintype.card I : ℝ) - 1) := by
  rw [first_eq, Finset.expect_eq_sum_div_card, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨r⟩), Nat.cast_one]
  congr 1
  refine Finset.sum_eq_single_of_mem s (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ _⟩)
    fun i hi his => ?_
  by_contra hx
  have he := (pair_support a r i z).mp hx
  exact his (Or.resolve_left ((h i).mp ((he i).mpr (Or.inr rfl))) (Finset.mem_erase.mp hi).1)

omit [∀ i, Nontrivial (Z i)] in
private theorem first_off {r s : I} (z : ∀ i, Z i)
    (h : ∀ i, z i = a i ↔ i = r ∨ i = s) (i : I) (hi : i ∉ ({r, s} : Finset I)) :
    first a i z = 0 := by
  have hx : z i ≠ a i := by
    intro hz
    apply hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (h i).mp hz
  simp [first, hit, hx]

private theorem first_average {r s : I} (hrs : r ≠ s) (z : ∀ i, Z i)
    (h : ∀ i, z i = a i ↔ i = r ∨ i = s) (f : I → ℝ) :
    (𝔼 i, first a i z * f i) =
      pair a r s z / ((Fintype.card I : ℝ) - 1) * (f r + f s) / Fintype.card I := by
  have h' (i : I) : z i = a i ↔ i = s ∨ i = r := (h i).trans or_comm
  rw [Fintype.expect_eq_sum_div_card,
    ← Finset.sum_subset (Finset.subset_univ ({r, s} : Finset I))
      (fun i _ hi => by rw [first_off a z h i hi, zero_mul]),
    Finset.sum_insert (by simp [hrs] : r ∉ ({s} : Finset I)), Finset.sum_singleton,
    first_value a hrs z h, first_value a hrs.symm z h', pair_swap a s r z, mul_add]

private theorem L_value {r s : I} (hrs : r ≠ s) (z : ∀ i, Z i)
    (h : ∀ i, z i = a i ↔ i = r ∨ i = s) :
    L a z = pair a r s z / ((Fintype.card I : ℝ) - 1) * 2 / Fintype.card I := by
  simpa only [L, mul_one, one_add_one_eq_two] using first_average a hrs z h (fun _ => 1)

/-- On a two-hit residue, the conditional expectation of every
statistic of the first label is the fair average at the two hits. -/
theorem first_conditional {r s : I} (hrs : r ≠ s) (z : ∀ i, Z i)
    (h : ∀ i, z i = a i ↔ i = r ∨ i = s) (f : I → ℝ) :
    (𝔼 i, first a i z * f i) = L a z * ((f r + f s) / 2) := by
  rw [first_average a hrs z h f, L_value a hrs z h]
  ring

theorem L_support [Nontrivial I] (z : ∀ i, Z i) :
    L a z ≠ 0 ↔ ∃ r s : I, r ≠ s ∧ ∀ i, (z i = a i ↔ i = r ∨ i = s) := by
  constructor
  · intro h
    by_contra hbad
    apply h
    have hv (r : I) : first a r z = 0 := by
      rw [first_eq, Finset.expect_eq_sum_div_card,
        Finset.sum_eq_zero (fun s hs => by
          by_contra hne
          exact hbad ⟨r, s, (Finset.mem_erase.mp hs).1.symm, (pair_support a r s z).mp hne⟩),
        zero_div]
    simp only [L, hv, Finset.expect_const_zero]
  · rintro ⟨r, s, hrs, h⟩
    have hi : 1 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.one_lt_card
    rw [L_value a hrs z h]
    exact div_ne_zero (mul_ne_zero (div_ne_zero ((pair_support a r s z).mpr h)
      (sub_pos.mpr hi).ne') (by norm_num)) (by positivity)

omit [Fintype I] [DecidableEq I] in
private theorem miss_bounds (i : I) (x : Z i) :
    0 ≤ miss a i x ∧ miss a i x ≤ (1 - (Fintype.card (Z i) : ℝ)⁻¹)⁻¹ := by
  have h := (inv_pos.mpr (denom_pos (Z := Z) i)).le
  by_cases hx : x = a i <;> simp [miss, hx, one_div, h]

theorem U_nonneg (r : I) (z : ∀ i, Z i) : 0 ≤ U a r z := by
  unfold U
  refine Finset.expect_nonneg fun s hs => ?_
  rw [second_formula a (Finset.mem_erase.mp hs).1 z]
  refine mul_nonneg ?_ (Finset.prod_nonneg fun i _ => (miss_bounds a i (z i)).1)
  unfold hit
  split <;> positivity

omit [DecidableEq I] in
theorem penalty_exp :
    (∏ i, (1 - (Fintype.card (Z i) : ℝ)⁻¹)⁻¹) ≤
      Real.exp (2 * ∑ i, (Fintype.card (Z i) : ℝ)⁻¹) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (inv_pos.mpr (denom_pos (Z := Z) i)).le) fun i _ => ?_
  have hN : (2 : ℝ) ≤ Fintype.card (Z i) := by
    exact_mod_cast (show 2 ≤ Fintype.card (Z i) from Fintype.one_lt_card)
  have hi : (Fintype.card (Z i) : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN
  have hp : 0 ≤ (Fintype.card (Z i) : ℝ)⁻¹ := by positivity
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [← one_div, div_le_iff₀ (denom_pos (Z := Z) i)]
  nlinarith only [mul_nonneg hp (sub_nonneg.mpr hi)]

private theorem second_le {r s : I} (hs : s ≠ r) (z : ∀ i, Z i) :
    second a r s z ≤ (∏ i, (1 - (Fintype.card (Z i) : ℝ)⁻¹)⁻¹) * hit a s (z s) := by
  rw [second_formula a hs z, mul_comm (hit a s (z s))]
  have hh : 0 ≤ hit a s (z s) := by unfold hit; split <;> positivity
  refine mul_le_mul_of_nonneg_right ?_ hh
  refine (Finset.prod_le_prod₀ (fun i _ => (miss_bounds a i (z i)).1)
    (fun i _ => (miss_bounds a i (z i)).2)).trans ?_
  refine Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
    (fun i _ => (inv_pos.mpr (denom_pos (Z := Z) i)).le) fun i _ _ => ?_
  rw [← one_div, le_div_iff₀ (denom_pos (Z := Z) i), one_mul]
  exact sub_le_self _ (by positivity)

theorem U_le (r : I) (z : ∀ i, Z i) :
    U a r z ≤ (∏ i, (1 - (Fintype.card (Z i) : ℝ)⁻¹)⁻¹) *
      (𝔼 s ∈ Finset.univ.erase r, hit a s (z s)) := by
  unfold U
  rw [Finset.mul_expect]
  exact Finset.expect_le_expect fun _ hs => second_le a (Finset.mem_erase.mp hs).1 z

omit [Fintype I] [DecidableEq I] [∀ i, Nontrivial (Z i)] in
private theorem hit_bounds {B : ℝ} (i : I) (x : Z i) (hB : (Fintype.card (Z i) : ℝ) ≤ B) :
    0 ≤ hit a i x ∧ hit a i x ≤ B := by
  unfold hit
  split
  · exact ⟨by positivity, hB⟩
  · exact ⟨le_rfl, le_trans (by positivity) hB⟩

private theorem second_cap {r s : I} (hs : s ≠ r) (z : ∀ i, Z i)
    {B : ℝ} (hB : ∀ i, (Fintype.card (Z i) : ℝ) ≤ B) :
    second a r s z ≤ Real.exp (2 * ∑ i, (Fintype.card (Z i) : ℝ)⁻¹) * B :=
  (second_le a hs z).trans
    (mul_le_mul (penalty_exp (Z := Z)) (hit_bounds a s (z s) (hB s)).2
      (hit_bounds a s (z s) (hB s)).1 (Real.exp_pos _).le)

/-- Uniform one-row bound using the unique surviving second label. -/
theorem U_cap [Nontrivial I] (r : I) (z : ∀ i, Z i)
    {B : ℝ} (hB : ∀ i, (Fintype.card (Z i) : ℝ) ≤ B) :
    U a r z ≤ Real.exp (2 * ∑ i, (Fintype.card (Z i) : ℝ)⁻¹) * B /
      ((Fintype.card I : ℝ) - 1) := by
  have hi : 1 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.one_lt_card
  rw [U, Finset.expect_eq_sum_div_card, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hi.le)
  by_cases h : ∃ s ∈ Finset.univ.erase r, second a r s z ≠ 0
  · obtain ⟨s, hs, hn⟩ := h
    rw [Finset.sum_eq_single_of_mem s hs (fun t ht hts => by
      by_contra ht'
      exact hts (second_unique a (Finset.mem_erase.mp ht).1 z ht' hn))]
    exact second_cap a (Finset.mem_erase.mp hs).1 z hB
  · push Not at h
    rw [Finset.sum_eq_zero h]
    exact mul_nonneg (Real.exp_pos _).le (le_trans (by positivity) (hB r))

theorem L_nonneg (z : ∀ i, Z i) : 0 ≤ L a z := by
  unfold L
  refine Finset.expect_nonneg fun r _ => mul_nonneg ?_ (U_nonneg a r z)
  unfold hit
  split <;> positivity

/-- At a contributing residue both orderings give precisely the same
weight. Hence the extra factor is two, independent of the cell size. -/
theorem L_cap [Nontrivial I] (z : ∀ i, Z i)
    {B : ℝ} (hB : ∀ i, (Fintype.card (Z i) : ℝ) ≤ B) :
    L a z ≤ (Real.exp (2 * ∑ i, (Fintype.card (Z i) : ℝ)⁻¹) * B ^ 2) /
      ((Fintype.card I : ℝ) - 1) * 2 / Fintype.card I := by
  have hi : 1 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hden := sub_pos.mpr hi
  by_cases h : L a z = 0
  · rw [h]
    positivity
  obtain ⟨r, s, hrs, h⟩ := (L_support a z).mp h
  rw [L_value a hrs z h, pair_eq]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ hden.le) (by norm_num)) (by positivity)
  calc
    _ ≤ hit a r (z r) * (Real.exp (2 * ∑ i, (Fintype.card (Z i) : ℝ)⁻¹) * B) :=
      mul_le_mul_of_nonneg_left (second_cap a hrs.symm z hB) (hit_bounds a r (z r) (hB r)).1
    _ ≤ B * (Real.exp (2 * ∑ i, (Fintype.card (Z i) : ℝ)⁻¹) * B) :=
      mul_le_mul_of_nonneg_right (hit_bounds a r (z r) (hB r)).2
        (mul_nonneg (Real.exp_pos _).le (le_trans (by positivity) (hB r)))
    _ = _ := by ring

theorem erase_mean [Nontrivial I] (f : I → ℝ) :
    (𝔼 r : I, 𝔼 s ∈ Finset.univ.erase r, f s) = 𝔼 s, f s := by
  have h (r : I) : (𝔼 s ∈ Finset.univ.erase r, f s) =
      ((∑ s, f s) - f r) / ((Fintype.card I : ℝ) - 1) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one,
      Finset.sum_erase_eq_sub (Finset.mem_univ r)]
  have hi : 1 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.one_lt_card
  simp only [h, ← Finset.expect_div, Finset.expect_sub_distrib, Fintype.expect_const]
  rw [div_eq_iff (sub_pos.mpr hi).ne', ← Fintype.card_mul_expect f]
  ring

end SarnakK.CellLaw
