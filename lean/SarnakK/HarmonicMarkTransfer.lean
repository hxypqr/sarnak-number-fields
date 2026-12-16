module

public import SarnakK.SeparatedPacking

/-!
# Introducing two prime marks into a harmonic test

Independent upper bounds on the two mean square errors suffice, even
though the same test may depend on both lists of primes. After marking
with the entire first family, partitioning it into narrow boxes and
retaining one box costs nothing. The retained marked correlation equals
an actual correlation with the lowered test by `trlevels`.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Filter NumberField
open scoped NumberField BigOperators Classical

variable {K : Type} [Field K] [NumberField K]

/-- The square of the finite harmonic norm, using the same denominator
as the bilinear pairing. -/
def harmonicMoment (S : Finset (𝓞 K)) (f : 𝓞 K → ℂ) : ℝ :=
  ∑ n ∈ S, ‖f n‖ ^ 2 / ‖normN n‖

theorem annulus_harmonic_bound (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      harmonicMoment (annulus K L X) (fun _ => 1) ≤ B ^ 2 := by
  have hl : 0 < L := zero_lt_one.trans hL
  obtain ⟨C,hC,hc⟩ := annulus_card_bound e L hL
  let d := Module.finrank ℚ K
  refine ⟨Real.sqrt (C * L ^ d), by positivity, ?_⟩
  filter_upwards [hc, eventually_gt_atTop (0 : ℝ)] with X hcard hX
  have hm (n : 𝓞 K) (hn : n ∈ annulus K L X) : (X / L) ^ d ≤ ‖normN n‖ := by
    have hnorm : (Ideal.absNorm (Ideal.span {n}) : ℝ) = (|Algebra.norm ℚ (n : K)| : ℚ) := by
      rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, ← Int.cast_abs,
        Rat.cast_intCast, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [normN, Complex.norm_natCast, hnorm, ← InfinitePlace.prod_eq_abs_norm]
    calc
      _ = ∏ v : InfinitePlace K, (X / L) ^ v.mult := by
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => ?_
        apply pow_le_pow_left₀ (by positivity)
        rw [← InfinitePlace.norm_embedding_eq]
        exact ((mem_annulus.mp hn) _).1
  unfold harmonicMoment
  rw [Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _n ∈ annulus K L X, 1 / (X / L) ^ d := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [norm_one, one_pow]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (hm n hn)
    _ = ((annulus K L X).card : ℝ) / (X / L) ^ d := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ C * X ^ d / (X / L) ^ d := div_le_div_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [div_pow]; field_simp

private theorem harmonic_cauchy (S : Finset (𝓞 K)) (f g : 𝓞 K → ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : harmonicMoment S f ≤ a ^ 2) (hg : harmonicMoment S g ≤ b ^ 2) :
    ∑ n ∈ S, ‖f n‖ * ‖g n‖ / ‖normN n‖ ≤ a * b := by
  let v (u : 𝓞 K → ℂ) (n : 𝓞 K) := ‖u n‖ / Real.sqrt ‖normN n‖
  have hv (u : 𝓞 K → ℂ) : ∑ n ∈ S, v u n ^ 2 = harmonicMoment S u := by
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold v
    rw [div_pow, Real.sq_sqrt (norm_nonneg _)]
  have hm : (∑ n ∈ S, ‖f n‖ * ‖g n‖ / ‖normN n‖) = ∑ n ∈ S, v f n * v g n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold v
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt (norm_nonneg _)]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq S (v f) (v g)
  rw [hv, hv] at hs
  have hnonneg : 0 ≤ harmonicMoment S g := by
    exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _)
  rw [hm]
  by_contra! h
  have hlt := mul_self_lt_mul_self (mul_nonneg ha hb) h
  rw [← sq, ← sq, mul_pow] at hlt
  exact hlt.not_ge (hs.trans (mul_le_mul hf hg hnonneg (sq_nonneg _)))

/-- Two marks can be attached to the same test. No bound for a joint
fourth moment is needed at this step. -/
theorem attach_marks (S : Finset (𝓞 K)) (U W F : 𝓞 K → ℂ)
    (hF : ∀ n, ‖F n‖ ≤ 1) {B ε : ℝ} (hB : 0 ≤ B) (he : 0 ≤ ε)
    (hS : harmonicMoment S (fun _ => 1) ≤ B ^ 2)
    (hU : harmonicMoment S (fun n => U n - 1) ≤ ε ^ 2)
    (hW : harmonicMoment S (fun n => W n - 1) ≤ ε ^ 2) :
    (harmonic S (fun n => (weight .liouville n : ℂ)) F).re - (2 * ε * B + ε ^ 2) ≤
      (harmonic S (fun n => (weight .liouville n : ℂ) * W n * U n) F).re := by
  let u (n : 𝓞 K) := U n - 1
  let w (n : 𝓞 K) := W n - 1
  let l (n : 𝓞 K) := (weight .liouville n : ℂ)
  have hu := harmonic_cauchy S u (fun _ => 1) he hB hU hS
  have hw := harmonic_cauchy S w (fun _ => 1) he hB hW hS
  have huw := harmonic_cauchy S u w he he hU hW
  simp only [norm_one, mul_one] at hu hw
  have hd : ‖harmonic S l F - harmonic S (fun n => l n * W n * U n) F‖ ≤
      2 * ε * B + ε ^ 2 := by
    unfold harmonic
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ S, (‖u n‖ / ‖normN n‖ + ‖w n‖ / ‖normN n‖ +
          ‖u n‖ * ‖w n‖ / ‖normN n‖) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hlo : ‖l n * F n‖ ≤ 1 := by
          unfold l
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (abs_weight_le_one _ _)).trans (hF n)
        have hid : l n * F n - l n * W n * U n * F n =
            -(l n * F n) * (u n + w n + u n * w n) := by
          unfold u w
          ring
        rw [← sub_div, hid, norm_div, norm_mul, norm_neg, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
        refine (mul_le_of_le_one_left (norm_nonneg _) hlo).trans ?_
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        linarith only [hu,hw,huw]
  have hr := (Complex.re_le_norm _).trans hd
  rw [Complex.sub_re] at hr
  change (harmonic S l F).re - (2 * ε * B + ε ^ 2) ≤
    (harmonic S (fun n => l n * W n * U n) F).re
  linarith only [hr]

/-- Coefficients may include the normalizing denominator. -/
def weightedMark (Q : Finset (𝓞 K)) (a : 𝓞 K → ℝ) (n : 𝓞 K) : ℂ :=
  ∑ q ∈ Q, if n ∈ Ideal.span {q} then (a q : ℂ) else 0

theorem weightedMark_mul (Q : Finset (𝓞 K)) (a : 𝓞 K → ℝ)
    (hQ : ∀ q ∈ Q, Prime (Ideal.span {q})) {p : 𝓞 K} (hp : Prime (Ideal.span {p}))
    (hd : ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p}) (n : 𝓞 K) :
    weightedMark Q a (p*n) = weightedMark Q a n := by
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := Ideal.isPrime_of_prime (hQ q hq)
  have hne : p ∉ Ideal.span {q} := by
    intro h
    exact hd q hq (((Ideal.isPrime_of_prime hp).isMaximal_of_ne_bot hp.ne_zero).eq_of_le
      hq'.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h)).symm
  have hiff : p*n ∈ Ideal.span {q} ↔ n ∈ Ideal.span {q} :=
    ⟨fun h => (hq'.mem_or_mem h).resolve_left hne,
      fun h => (Ideal.span {q}).mul_mem_left p h⟩
  simp only [hiff]

def realMass (P : Finset (𝓞 K)) : ℝ := ∑ p ∈ P, 1 / ‖normN p‖

theorem realMass_cast (P : Finset (𝓞 K)) : (realMass P : ℂ) = mass P := by
  simp only [realMass, mass, normN, Complex.norm_natCast, Complex.ofReal_sum,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]

theorem realMass_pos {P : Finset (𝓞 K)} (hne : P.Nonempty)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) : 0 < realMass P := by
  refine Finset.sum_pos (fun p h => ?_) hne
  apply one_div_pos.mpr
  rw [normN, Complex.norm_natCast]
  apply Nat.cast_pos.mpr
  rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
  exact (hp p h).ne_zero

private theorem mass_nonzero {P : Finset (𝓞 K)} (hne : P.Nonempty)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) : mass P ≠ 0 := by
  rw [← realMass_cast]
  exact_mod_cast (realMass_pos hne hp).ne'

theorem norm_lower_le_one {P : Finset (𝓞 K)} (hne : P.Nonempty)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (F : 𝓞 K → ℂ)
    (hF : ∀ n, ‖F n‖ ≤ 1) (m : 𝓞 K) : ‖lower P F m‖ ≤ 1 := by
  have hv := realMass_pos hne hp
  refine le_of_mul_le_mul_left ?_ hv
  rw [mul_one]
  unfold lower
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hv.le) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [norm_div, norm_neg, norm_mul, ← realMass_cast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hv, ← mul_div_assoc, mul_div_mul_left _ _ hv.ne']
  exact div_le_div_of_nonneg_right (hF _) (norm_nonneg _)

/-- The actual support condition, excluding spurious zero quotients in
the larger finite window `preimages`. -/
theorem lower_vanishes (P : Finset (𝓞 K)) (S : Finset (𝓞 K)) (F : 𝓞 K → ℂ)
    (hout : ∀ n ∉ S, F n = 0) (m : 𝓞 K) (hm : ∀ p ∈ P, p*m ∉ S) :
    lower P F m = 0 := by
  exact Finset.sum_eq_zero fun p hp => by rw [hout _ (hm p hp), neg_zero, zero_div]

variable {ι : Type}

private theorem first_level_sum (S P : Finset (𝓞 K)) (W F : 𝓞 K → ℂ)
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p})) :
    (realMass P : ℂ) * harmonic S (level P W 1) F =
      ∑ n ∈ S, ((weight .liouville n : ℂ) * W n * F n / normN n) *
        ∑ p ∈ P, if p ∣ n then (1 : ℂ) else 0 := by
  have h (n : 𝓞 K) : mass P * orderedMass P 1 n =
      ∑ p ∈ P, if p ∣ n then (1 : ℂ) else 0 := by
    simp only [orderedMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpn : p ∣ n
    · rw [ite_eq_left hpn, ite_eq_left hpn, mul_div_cancel₀ _ (mass_nonzero hne hp)]
    · simp [hpn]
  rw [realMass_cast, harmonic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← h n, level]
  ring

/-- Select one angular piece of the full prime family by its actual
reciprocal mass. No estimate for the minimum mass of a piece is used. -/
theorem select_mark_piece (S : Finset (𝓞 K)) (I : Finset ι) (P : ι → Finset (𝓞 K))
    (hI : I.Nonempty) (hne : ∀ i ∈ I, (P i).Nonempty)
    (hd : Set.PairwiseDisjoint (↑I) P)
    (hp : ∀ p ∈ I.biUnion P, Prime (Ideal.span {p})) (W F : 𝓞 K → ℂ) :
    ∃ i ∈ I, (harmonic S (level (I.biUnion P) W 1) F).re ≤
      (harmonic S (level (P i) W 1) F).re := by
  have hp' (i : ι) (hi : i ∈ I) (p : 𝓞 K) (h : p ∈ P i) : Prime (Ideal.span {p}) :=
    hp p (Finset.mem_biUnion.mpr ⟨i,hi,h⟩)
  have hu : (I.biUnion P).Nonempty := by
    obtain ⟨i,hi⟩ := hI
    obtain ⟨p,h⟩ := hne i hi
    exact ⟨p,Finset.mem_biUnion.mpr ⟨i,hi,h⟩⟩
  have hm : realMass (I.biUnion P) = ∑ i ∈ I, realMass (P i) := by
    unfold realMass
    rw [Finset.sum_biUnion hd]
  have he : (realMass (I.biUnion P) : ℂ) * harmonic S (level (I.biUnion P) W 1) F =
      ∑ i ∈ I, (realMass (P i) : ℂ) * harmonic S (level (P i) W 1) F := by
    rw [first_level_sum S _ W F hu hp]
    have hpiece : (∑ i ∈ I, (realMass (P i) : ℂ) * harmonic S (level (P i) W 1) F) =
        ∑ i ∈ I, ∑ n ∈ S, ((weight .liouville n : ℂ) * W n * F n / normN n) *
          ∑ p ∈ P i, if p ∣ n then (1 : ℂ) else 0 :=
      Finset.sum_congr rfl fun i hi => first_level_sum S (P i) W F (hne i hi) (hp' i hi)
    rw [hpiece, Finset.sum_comm (s := I)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_biUnion hd, Finset.mul_sum]
  have hr := congrArg Complex.re he
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hr
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image I
    (fun i => (harmonic S (level (P i) W 1) F).re) hI
  refine ⟨i,hi, le_of_mul_le_mul_left ?_ (realMass_pos hu hp)⟩
  rw [hr,hm,Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (hmax j hj) (realMass_pos (hne j hj) (hp' j hj)).le

/-- Select a group of prime multipliers and transfer the actual pairing.
The second list has arbitrary real normalized weights. Its disjointness
from the first concerns generated ideals, including all associates. -/
theorem marked_lower_bound (S : Finset (𝓞 K)) (I : Finset ι) (P : ι → Finset (𝓞 K))
    (hI : I.Nonempty) (hne : ∀ i ∈ I, (P i).Nonempty)
    (hd : Set.PairwiseDisjoint (↑I) P)
    (hp : ∀ p ∈ I.biUnion P, Prime (Ideal.span {p}))
    (Q : Finset (𝓞 K)) (a : 𝓞 K → ℝ) (hQ : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hdisj : ∀ p ∈ I.biUnion P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p})
    (F : 𝓞 K → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (hout : ∀ n ∉ S, F n = 0)
    {B ε : ℝ} (hB : 0 ≤ B) (he : 0 ≤ ε)
    (hS : harmonicMoment S (fun _ => 1) ≤ B ^ 2)
    (hU : harmonicMoment S (fun n => orderedMass (I.biUnion P) 1 n - 1) ≤ ε ^ 2)
    (hW : harmonicMoment S (fun n => weightedMark Q a n - 1) ≤ ε ^ 2) :
    ∃ i ∈ I, (∀ n, ‖lower (P i) F n‖ ≤ 1) ∧
      (∀ n, (∀ p ∈ P i, p*n ∉ S) → lower (P i) F n = 0) ∧
      (harmonic S (fun n => (weight .liouville n : ℂ)) F).re - (2 * ε * B + ε ^ 2) ≤
        (harmonic (preimages (P i) S) (level (P i) (weightedMark Q a) 0)
          (lower (P i) F)).re := by
  let W := weightedMark Q a
  have h1 := attach_marks S (orderedMass (I.biUnion P) 1) W F hF hB he hS hU hW
  obtain ⟨i,hi,h2⟩ := select_mark_piece S I P hI hne hd hp W F
  have hmem (p : 𝓞 K) (h : p ∈ P i) : p ∈ I.biUnion P := Finset.mem_biUnion.mpr ⟨i,hi,h⟩
  have hp' (p : 𝓞 K) (h : p ∈ P i) := hp p (hmem p h)
  have hwinv : ∀ p ∈ P i, ∀ m, W (p*m) = W m :=
    fun p h => weightedMark_mul Q a hQ (hp' p h) (hdisj p (hmem p h))
  refine ⟨i,hi,norm_lower_le_one (hne i hi) hp' F hF, lower_vanishes (P i) S F hout, ?_⟩
  rw [← trlevels (P i) hp' W hwinv S F hout 0]
  exact h1.trans h2

/-- The constants controlling separation and total harmonic mass are
independent of the number of groups and of the chosen prime elements. -/
theorem marked_lower_of_separated (e : Coordinates K) {L : ℝ} (hL : 1 < L)
    {H : ℕ → ℕ} {X : ℕ → ℝ} (hh : Tendsto H atTop atTop)
    (hx : Tendsto X atTop atTop) (hs : Subpower H X) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℕ, 0 < C ∧ ∀ᶠ j in atTop,
      ∀ A : Finset (𝓞 K), A ⊆ annulus K L (X j) → SeparatedCentres A (C * H j) →
      ∀ T : Set (𝓞 K → ℂ), ∀ w : ↥A → AdmissibleTests T,
      (∀ y : ↥A, ρ ≤ testCorrelation e (H j) y.val (w y).val) →
      ∀ (I : Finset ι) (P : ι → Finset (𝓞 K)), I.Nonempty → (∀ i ∈ I, (P i).Nonempty) →
      Set.PairwiseDisjoint (↑I) P → (∀ p ∈ I.biUnion P, Prime (Ideal.span {p})) →
      ∀ (Q : Finset (𝓞 K)) (a : 𝓞 K → ℝ), (∀ q ∈ Q, Prime (Ideal.span {q})) →
      (∀ p ∈ I.biUnion P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p}) →
      ∀ ε : ℝ, 0 ≤ ε →
      harmonicMoment (annulus K (2 * L) (X j)) (fun n => orderedMass (I.biUnion P) 1 n - 1)
          ≤ ε ^ 2 →
      harmonicMoment (annulus K (2 * L) (X j)) (fun n => weightedMark Q a n - 1) ≤ ε ^ 2 →
      ∃ i ∈ I, ∃ (c : ↥A → ℂ) (F : 𝓞 K → ℂ), (∀ y, ‖c y‖ = 1) ∧
        (∀ n, ‖F n‖ ≤ 1) ∧ (∀ n ∉ annulus K (2 * L) (X j), F n = 0) ∧
        (∀ r ≤ H j, ∀ z : 𝓞 K, (∀ t ∈ cube e r, F (z+t) = 0) ∨
          ∃ y : ↥A, ∀ t ∈ cube e r, F (z+t) =
            if z+t-y.val ∈ cube e (H j) then c y * (w y).val (z+t-y.val) else 0) ∧
        (∀ n, ‖lower (P i) F n‖ ≤ 1) ∧
        (∀ n, (∀ p ∈ P i, p*n ∉ annulus K (2 * L) (X j)) → lower (P i) F n = 0) ∧
        ρ / 2 * ((H j : ℝ) ^ Module.finrank ℚ K * A.card) ≤
          (L * X j) ^ Module.finrank ℚ K *
            ((harmonic (preimages (P i) (annulus K (2 * L) (X j)))
              (level (P i) (weightedMark Q a) 0) (lower (P i) F)).re +
              (2 * ε * B + ε ^ 2)) := by
  obtain ⟨B,hB,hbound⟩ := annulus_harmonic_bound e (L := 2 * L) (by linarith)
  obtain ⟨C,hC,hpack⟩ := separated_harmonic_packing e hL hh hx hs hρ
  refine ⟨B,hB,C,hC,?_⟩
  filter_upwards [hx.eventually hbound,hpack,hx.eventually (eventually_gt_atTop 0)]
    with j hmass hj hX
  intro A hA hsep T w hw I P hI hne hd hp Q a hQ hdisj ε he hU hW
  obtain ⟨c,F,hc,hF,hout,_,hlocal,hpair⟩ := hj A hA hsep T w hw
  obtain ⟨i,hi,hlo,hzero,hpair'⟩ := marked_lower_bound _ I P hI hne hd hp
    Q a hQ hdisj F hF hout hB.le he hmass hU hW
  have hl : 0 < L := zero_lt_one.trans hL
  exact ⟨i,hi,c,F,hc,hF,hout,hlocal,hlo,hzero,
    hpair.trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hpair') (by positivity))⟩

end SarnakK.PrimeTransfer
