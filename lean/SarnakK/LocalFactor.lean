module

public import SarnakK.CubeExpansion
public import SarnakK.PairForms

/-!
# Local factors of the cube forms

The forms use the origin and increment coordinates of `gowersPower_real`.
Translating one increment proves exact independence of any two different
vertices. A second-order inclusion-exclusion estimate then bounds the local
factor for every subset of vertices.

For R = 𝓞 K / p we also bound the nonunit density. Among the p translates
of an element by the prime field, the nonunits generate pairwise comaximal
proper ideals. The Chinese remainder theorem bounds their number by [K : ℚ].
This argument also covers ramified primes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.LocalFactor

open scoped NumberField Classical BigOperators

section Independence
variable {R : Type} [AddCommGroup R] [Fintype R] {m : ℕ}

def form (w : Finset (Fin m)) (z : R × (Fin m → R)) : R :=
  z.1 + ∑ i ∈ w, z.2 i

private lemma shift_average {G : Type} [AddCommGroup G] [Fintype G]
    (d : R → G) (f : G → ℝ) :
    (𝔼 z, f z) = 𝔼 z, 𝔼 t, f (z + d t) := by
  rw [Finset.expect_comm]
  have h (t : R) : (𝔼 z, f (z + d t)) = 𝔼 z, f z :=
    Fintype.expect_equiv (Equiv.addRight (d t)) _ _ (fun _ => rfl)
  simp only [h, Fintype.expect_const]

theorem form_uniform (w : Finset (Fin m)) (f : R → ℝ) :
    (𝔼 z, f (form w z)) = 𝔼 t, f t := by
  let d (t : R) : R × (Fin m → R) := (t, 0)
  have h (z : R × (Fin m → R)) (t : R) : form w (z + d t) = form w z + t := by
    simp only [form, Prod.fst_add, Prod.snd_add, d, add_zero]
    abel
  have he (x : R) : (𝔼 t, f (x + t)) = 𝔼 t, f t :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  rw [shift_average d (fun z => f (form w z))]
  simp only [h, he, Fintype.expect_const]

private lemma form_pair_aux {a b : Finset (Fin m)} {i : Fin m}
    (ha : i ∈ a) (hb : i ∉ b) (f g : R → ℝ) :
    (𝔼 z, f (form a z) * g (form b z)) = (𝔼 x, f x) * (𝔼 x, g x) := by
  let d (t : R) : R × (Fin m → R) := (0, fun j => if i = j then t else 0)
  have hd (w : Finset (Fin m)) (z : R × (Fin m → R)) (t : R) :
      form w (z + d t) = form w z + (if i ∈ w then t else 0) := by
    simp only [form, Prod.fst_add, Prod.snd_add, d, add_zero, Pi.add_apply,
      Finset.sum_add_distrib, Finset.sum_ite_eq, add_assoc]
  have he (x : R) : (𝔼 t, f (x + t)) = 𝔼 t, f t :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  rw [shift_average d (fun z => f (form a z) * g (form b z))]
  simp only [hd, ite_eq_left ha, ite_eq_right hb, add_zero, ← Finset.expect_mul, he]
  rw [← Finset.mul_expect, form_uniform]

/-- No invertibility or characteristic hypothesis is needed. -/
theorem form_pair {a b : Finset (Fin m)} (hab : a ≠ b) (f g : R → ℝ) :
    (𝔼 z, f (form a z) * g (form b z)) = (𝔼 x, f x) * (𝔼 x, g x) := by
  by_cases h : a ⊆ b
  · obtain ⟨i, hi, ha⟩ := Finset.not_subset.mp
      (show ¬ b ⊆ a from fun h' => hab (Finset.Subset.antisymm h h'))
    simpa only [mul_comm] using form_pair_aux hi ha g f
  · obtain ⟨i, hi, hb⟩ := Finset.not_subset.mp h
    exact form_pair_aux hi hb f g

end Independence

private lemma union_bounds {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ 1 - ∏ i ∈ s, (1 - f i) ∧ 1 - ∏ i ∈ s, (1 - f i) ≤ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hp : 0 ≤ ∏ j ∈ s, (1 - f j) :=
      Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hf j).2
    constructor
    · linarith only [ih.1, mul_nonneg (hf i).1 hp]
    · linarith only [ih.2, mul_nonneg (hf i).1 ih.1]

section Product
variable {R : Type} [AddCommGroup R] [Fintype R] {m : ℕ}

/-- The first correction after inserting one more vertex lies between
zero and k u², both for the actual law and for the independent law. -/
theorem product_error (s : Finset (Finset (Fin m))) (f : R → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |(𝔼 z, ∏ w ∈ s, (1 - f (form w z))) - (1 - 𝔼 x, f x) ^ s.card| ≤
      (s.card : ℝ) * (s.card - 1 : ℝ) / 2 * (𝔼 x, f x) ^ 2 := by
  let u := 𝔼 x, f x
  have hu : 0 ≤ u ∧ u ≤ 1 := ⟨Finset.expect_nonneg (fun x _ => (hf x).1),
    Finset.expect_le Finset.univ_nonempty (fun x _ => (hf x).2)⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let P (z : R × (Fin m → R)) := ∏ w ∈ s, (1 - f (form w z))
    have hp (z : R × (Fin m → R)) := union_bounds s
      (fun w => f (form w z)) (fun w => hf _)
    have hl : 0 ≤ 𝔼 z, f (form a z) * (1 - P z) :=
      Finset.expect_nonneg fun z _ => mul_nonneg (hf _).1 (hp z).1
    have hr : (𝔼 z, f (form a z) * (1 - P z)) ≤ (s.card : ℝ) * u ^ 2 := by
      calc
        _ ≤ 𝔼 z, f (form a z) * ∑ w ∈ s, f (form w z) :=
          Finset.expect_le_expect fun z _ => mul_le_mul_of_nonneg_left (hp z).2 (hf _).1
        _ = ∑ _w ∈ s, u * u := by
          simp only [Finset.mul_sum]
          rw [Finset.expect_sum_comm]
          refine Finset.sum_congr rfl fun w hw => ?_
          exact form_pair (show a ≠ w from fun e => ha (e.symm ▸ hw)) f f
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, sq]
    have hc := union_bounds s (fun _ => u) (fun _ => hu)
    rw [Finset.prod_const, Finset.sum_const, nsmul_eq_mul] at hc
    have hcl := mul_nonneg hu.1 hc.1
    have hcr := mul_le_mul_of_nonneg_left hc.2 hu.1
    have hid (z : R × (Fin m → R)) :
        (∏ w ∈ insert a s, (1 - f (form w z))) =
          P z - f (form a z) + f (form a z) * (1 - P z) := by
      rw [Finset.prod_insert ha]
      unfold P
      ring
    simp only [hid, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      form_uniform, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, pow_succ]
    rcases abs_le.mp ih with ⟨h₁, h₂⟩
    unfold P u at *
    apply abs_le.mpr
    constructor
    · linarith only [h₁, hl, hcr]
    · linarith only [h₂, hr, hcl]

end Product

section Ring
variable {R : Type} [CommRing R] [Fintype R] {m : ℕ}

def bad (x : R) : ℝ := if ¬ IsUnit x then 1 else 0

def density (R : Type) [CommRing R] [Fintype R] : ℝ := 𝔼 x : R, bad x

def beta (R : Type) [CommRing R] [Fintype R] (s : Finset (Finset (Fin m))) : ℝ :=
  𝔼 z : R × (Fin m → R), ∏ w ∈ s, ((1 - bad (form w z)) / (1 - density R))

/-- On the whole vertex set this is precisely the normalized Gowers power
of the single-prime unit weight, with order m+1. -/
theorem beta_univ (R : Type) [CommRing R] [Fintype R] (m : ℕ) :
    beta R (Finset.univ : Finset (Finset (Fin (m+1)))) =
      gowersPower m (fun x : R => (((1 - bad x) / (1 - density R) : ℝ) : ℂ)) := by
  rw [gowersPower_real m (fun x : R => (1 - bad x) / (1 - density R)),
    beta, Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, ← pow_succ']
  rfl

theorem beta_error (s : Finset (Finset (Fin m))) (hu : density R < 1) :
    |beta R s - 1| ≤
      ((s.card : ℝ) * (s.card - 1 : ℝ) / 2 * density R ^ 2) / (1 - density R) ^ s.card := by
  have h : 0 < (1 - density R) ^ s.card := pow_pos (sub_pos.mpr hu) _
  have he := product_error s (bad (R := R)) (fun x => by unfold bad; split <;> norm_num)
  unfold beta
  simp only [Finset.prod_div_distrib, Finset.prod_const, ← Finset.expect_div]
  rw [div_sub_one h.ne', abs_div, abs_of_pos h]
  exact div_le_div_of_nonneg_right he h.le

private lemma count_nonunits {p D : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hc : Fintype.card R = p ^ D) (φ : ZMod p →+* R) (x : R) :
    (Finset.univ.filter (fun i : ZMod p => ¬ IsUnit (x + φ i))).card ≤ D := by
  let s := Finset.univ.filter (fun i : ZMod p => ¬ IsUnit (x + φ i))
  let I (i : s) : Ideal R := Ideal.span ({x + φ i.val} : Set R)
  have hI (i : s) : I i ≠ ⊤ :=
    fun h => (Finset.mem_filter.mp i.property).2 (Ideal.span_singleton_eq_top.mp h)
  have hcpr : Pairwise (fun i j => IsCoprime (I i) (I j)) := by
    intro i j hij
    have hn : i.val - j.val ≠ 0 := sub_ne_zero.mpr (fun h => hij (Subtype.ext h))
    have hu : IsUnit (φ (i.val - j.val)) := (isUnit_iff_ne_zero.mpr hn).map φ
    apply Ideal.isCoprime_iff_sup_eq.mpr
    refine Ideal.eq_top_of_isUnit_mem _ ?_ hu
    rw [map_sub, show φ i.val - φ j.val = (x + φ i.val) - (x + φ j.val) by abel]
    have hi : x + φ i.val ∈ I i := Ideal.subset_span (Set.mem_singleton _)
    have hj : x + φ j.val ∈ I j := Ideal.subset_span (Set.mem_singleton _)
    exact (I i ⊔ I j).sub_mem
      ((show I i ≤ I i ⊔ I j from le_sup_left) hi)
      ((show I j ≤ I i ⊔ I j from le_sup_right) hj)
  let π (i : s) : ZMod p →+* R ⧸ I i := (Ideal.Quotient.mk (I i)).comp φ
  have he (f : s → ZMod p) : ∃ y : R, ∀ i, Ideal.Quotient.mk (I i) y = π i (f i) :=
    Ideal.pi_quotient_surjective (I := I) hcpr (fun i => π i (f i))
  choose lift hlift using he
  have hinj : Function.Injective lift := by
    intro f g h
    funext i
    let _ : Nontrivial (R ⧸ I i) := Ideal.Quotient.nontrivial_iff.mpr (hI i)
    apply (π i).injective
    rw [← hlift, ← hlift, h]
  have h := Fintype.card_le_of_injective lift hinj
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, hc] at h
  exact (pow_le_pow_iff_right₀ hp.one_lt).mp h

/-- The arithmetic input for the local factor, valid for all finite
commutative rings of order p^D killed by the prime p. -/
theorem density_le {p D : ℕ} (hp : p.Prime) (hz : (p : R) = 0)
    (hc : Fintype.card R = p ^ D) : density R ≤ (D : ℝ) / p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom (ringChar.dvd hz) R
  unfold density
  rw [shift_average φ bad]
  refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  unfold bad
  rw [Finset.sum_boole]
  exact div_le_div_of_nonneg_right (by exact_mod_cast count_nonunits hp hc φ x)
    (by positivity)

theorem beta_bound {p D : ℕ} (hp : p.Prime) (hz : (p : R) = 0)
    (hc : Fintype.card R = p ^ D) (hlarge : 2 * D ≤ p) (s : Finset (Finset (Fin m))) :
    |beta R s - 1| ≤ 2 ^ s.card * (s.card : ℝ) ^ 2 * (D : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hD : (D : ℝ) / p ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp' (by norm_num), one_mul, mul_comm]
    exact_mod_cast hlarge
  have hu : 0 ≤ density R :=
    Finset.expect_nonneg (fun x _ => by unfold bad; split <;> norm_num)
  have h := density_le hp hz hc
  have hv : (1 : ℝ) / 2 ≤ 1 - density R := by linarith only [h, hD]
  have hv' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hv s.card
  refine (beta_error s (by linarith only [hv] : density R < 1)).trans ?_
  calc
    _ ≤ (s.card : ℝ) ^ 2 * density R ^ 2 / (1 - density R) ^ s.card := by
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg (by linarith only [hv]) _)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) s.card]
    _ ≤ (s.card : ℝ) ^ 2 * ((D : ℝ) / p) ^ 2 / ((1 : ℝ) / 2) ^ s.card :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h 2) (sq_nonneg _))
        (by positivity) hv'
    _ = _ := by
      rw [div_pow, one_div, inv_pow, div_inv_eq_mul]
      ring

end Ring

/-- The local Euler factor for 𝓞 K / p with k distinct cube vertices
has error at most 2^k k² [K : ℚ]² / p², uniformly in the vertex set. -/
theorem modRing_beta_bound (K : Type) [Field K] [NumberField K]
    {p m : ℕ} (hp : p.Prime) (hlarge : 2 * Module.finrank ℚ K ≤ p)
    (s : Finset (Finset (Fin m))) :
    letI : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    |beta (ModRing K p) s - 1| ≤
      2 ^ s.card * (s.card : ℝ) ^ 2 * (Module.finrank ℚ K : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
  let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
  have hz : (p : ModRing K p) = 0 := by
    rw [← map_natCast (reduceMod K p)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hc : Fintype.card (ModRing K p) = p ^ Module.finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card]
    have h := Ideal.absNorm_span_natCast (S := 𝓞 K) p
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, NumberField.RingOfIntegers.rank] at h
    exact h
  exact beta_bound hp hz hc hlarge s

end SarnakK.LocalFactor
