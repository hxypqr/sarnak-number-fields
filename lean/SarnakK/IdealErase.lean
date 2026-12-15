module

public import SarnakK.ComplexErase
public import SarnakK.IdealRows
public import SarnakK.IdealPair
public import SarnakK.Transversal

/-!
# Deleting the shifted ideal marks on a full cube

The normalized row has a scale-independent bound for every ideal of
norm at most a fixed multiple of the cube cardinality. The true maximum
over a finite dictionary can be taken after observing all residues.
The expectation here is the product residue law. For pairwise coprime
ideals the law on a complete period agrees with it by CRT.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology
open scoped NumberField BigOperators Classical

variable {K : Type} [Field K] [NumberField K]

def markedCubeRow (e : Coordinates K) (H : ℕ) (p : Ideal (𝓞 K))
    [Fintype (𝓞 K ⧸ p)] (a : ↥(cube e H) → ℂ) (z : 𝓞 K ⧸ p) : ℂ :=
  𝔼 x : ↥(cube e H), (mark (Ideal.Quotient.mk p (-x.val)) z : ℂ) * a x

theorem markedCubeRow_mk (e : Coordinates K) (H : ℕ) (p : Ideal (𝓞 K))
    [Fintype (𝓞 K ⧸ p)] (a : ↥(cube e H) → ℂ) (n : 𝓞 K) :
    markedCubeRow e H p a (Ideal.Quotient.mk p n) =
      𝔼 x : ↥(cube e H),
        (((if n + x.val ∈ p then (Ideal.absNorm p : ℝ) else 0) - 1 : ℝ) : ℂ) * a x := by
  simp only [markedCubeRow, mark, Ideal.Quotient.eq, sub_neg_eq_add, ideal_quotient_card]

theorem markedCubeRow_centered (e : Coordinates K) (H : ℕ) (p : Ideal (𝓞 K))
    [Fintype (𝓞 K ⧸ p)] (a : ↥(cube e H) → ℂ) :
    ∑ z, markedCubeRow e H p a z = 0 := by
  simp only [markedCubeRow, Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  rw [marked_row_centered Finset.univ (fun x : ↥(cube e H) => Ideal.Quotient.mk p (-x.val)) a,
    zero_div]

/-- The implied constant is uniform even for ideals varying with H. -/
theorem markedCubeRow_bound (e : Coordinates K) {L : ℝ} (hL : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ H : ℕ in atTop,
    ∀ (p : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ p)], p ≠ ⊥ →
      (Ideal.absNorm p : ℝ) ≤ L * (H : ℝ) ^ Module.finrank ℚ K →
    ∀ a : ↥(cube e H) → ℂ, (∀ x, ‖a x‖ ≤ 1) →
      ∀ z, ‖markedCubeRow e H p a z‖ ≤ B := by
  obtain ⟨c, hc, hrows⟩ := ideal_rows e
  refine ⟨L + c + 1, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hrows, eventually_gt_atTop (0 : ℕ)]
    with H hrow hH
  intro p _ hp hsize a ha z
  have hn : 0 < (Ideal.absNorm p : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp)
  let N := (H : ℝ) ^ Module.finrank ℚ K
  have hN : 0 < N := by unfold N; positivity
  have hcub : (Fintype.card ↥(cube e H) : ℝ) = N := by
    rw [Fintype.card_coe, card_cube, Nat.cast_pow]
  have hr := hrow (fun x : ↥(cube e H) => -x.val) (neg_cube_injective e H)
    (neg_cube_diameter e) p hp z
  rw [markedCubeRow, Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast,
    hcub, div_le_iff₀ hN]
  calc
    _ ≤ (L + c) * N + N := by
      refine marked_row_bound Finset.univ
        (fun x : ↥(cube e H) => Ideal.Quotient.mk p (-x.val)) a
        (fun _ => 1) (fun x _ => ha x) z ?_ ?_
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcub]
      · rw [ideal_quotient_card, Finset.sum_const, nsmul_eq_mul, mul_one]
        refine (mul_le_mul_of_nonneg_left hr hn.le).trans ?_
        rw [mul_add, mul_one, mul_div_cancel₀ _ hn.ne', add_mul]
        exact add_le_add hsize le_rfl
    _ = (L + c + 1) * N := by ring

/-- A complex dictionary estimate with the maximum inside the integral. -/
theorem erase_complex_max {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    {Z : I → Type} [∀ i, Fintype (Z i)] (a : J → ∀ i, Z i → ℂ)
    (hc : ∀ j i, ∑ x, a j i x = 0) {B : ℝ} (hB : 0 < B)
    (hb : ∀ j i x, ‖a j i x‖ ≤ B) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hsize : (Fintype.card J : ℝ) ≤ Real.exp (ε ^ 2 / 8 * Fintype.card I))
    (hlarge : 2 ≤ ε * (ε ^ 2 / 8 * Fintype.card I)) :
    (𝔼 z : (∀ i, Z i), ⨆ j, ‖𝔼 i, a j i (z i)‖) ∈ Set.Icc 0 (4 * B * ε) := by
  have hm (z : ∀ i, Z i) : ∃ j, ‖𝔼 i, a j i (z i)‖ = ⨆ k, ‖𝔼 i, a k i (z i)‖ :=
    exists_eq_ciSup_of_finite
  choose pick hp using hm
  have heq : (𝔼 z : (∀ i, Z i), ⨆ j, ‖𝔼 i, a j i (z i)‖) =
      (𝔼 z : (∀ i, Z i), ‖∑ i, a (pick z) i (z i)‖) / (Fintype.card I : ℝ) := by
    rw [Finset.expect_div]
    refine Finset.expect_congr rfl fun z _ => ?_
    rw [← hp z, Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  rw [heq]
  exact ⟨div_nonneg (Finset.expect_nonneg fun _ _ => norm_nonneg _) (by positivity),
    erase_complex_bound a hc hB hb pick he he' hsize hlarge⟩

/-- The mark deletion estimate (wt-delete), with varying ideals, cube
sizes and complex dictionaries. No lower norm bound on the ideals is
needed, and the array is allowed to depend on the ideal index. -/
theorem ideal_erase (e : Coordinates K) {α : Type} {l : Filter α}
    {I J : α → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    {P : α → ℕ} (p : ∀ n, I n → Ideal (𝓞 K)) [∀ n i, Fintype (𝓞 K ⧸ p n i)]
    (A : ∀ n, J n → I n → ↥(cube e (P n)) → ℂ) {L : ℝ} (hL : 0 < L)
    (hP : Tendsto P l atTop)
    (hnorm : ∀ᶠ n in l, ∀ i, p n i ≠ ⊥ ∧
      (Ideal.absNorm (p n i) : ℝ) ≤ L * (P n : ℝ) ^ Module.finrank ℚ K)
    (hA : ∀ᶠ n in l, ∀ j i x, ‖A n j i x‖ ≤ 1)
    (hM : Tendsto (fun n => Fintype.card (I n)) l atTop)
    (hJ : Tendsto (fun n => Real.log (Fintype.card (J n)) / Fintype.card (I n)) l (𝓝 0)) :
    Tendsto (fun n => 𝔼 z : (∀ i, 𝓞 K ⧸ p n i),
      ⨆ j : J n, ‖𝔼 i, markedCubeRow e (P n) (p n i) (A n j i) (z i)‖) l (𝓝 0) := by
  obtain ⟨B, hB, hrow⟩ := markedCubeRow_bound e hL
  have hm : Tendsto (fun n => (Fintype.card (I n) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := min (δ / (8 * B)) 1
  have he : 0 < ε := by unfold ε; positivity
  have hsmall : 4 * B * ε < δ := by
    have hle : ε ≤ δ / (8 * B) := min_le_left _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 8 * B)).mp hle, hδ]
  filter_upwards [hnorm, hA, hP.eventually hrow, hm.eventually (eventually_gt_atTop 0),
    hm.eventually (eventually_ge_atTop (2 / (ε * (ε^2/8)))),
    hJ.eventually (gt_mem_nhds (by positivity : 0 < ε^2/8))]
      with n hp ha hr hpos hcard hlog
  have hlarge : 2 ≤ ε * (ε ^ 2 / 8 * Fintype.card (I n)) := by
    rw [← mul_assoc, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hcard
  have hsize : (Fintype.card (J n) : ℝ) ≤ Real.exp (ε ^ 2 / 8 * Fintype.card (I n)) :=
    (Real.log_le_iff_le_exp (by positivity)).mp ((div_lt_iff₀ hpos).mp hlog).le
  have h := erase_complex_max (Z := fun i => 𝓞 K ⧸ p n i)
    (fun j i => markedCubeRow e (P n) (p n i) (A n j i))
    (fun j i => markedCubeRow_centered _ _ _ _) hB
    (fun j i => hr _ (hp i).1 (hp i).2 _ (ha j i)) he (min_le_right _ _) hsize hlarge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h.1]
  exact h.2.trans_lt hsmall

/-- A single uniform residue of the start suffices. Each occurrence of
the start uses the same representative, including across the maximum. -/
theorem ideal_erase_period (e : Coordinates K) {α : Type} {l : Filter α}
    {I J : α → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    {P : α → ℕ} (p : ∀ n, I n → Ideal (𝓞 K)) [∀ n i, Fintype (𝓞 K ⧸ p n i)]
    [∀ n, Fintype (𝓞 K ⧸ (⨅ i, p n i))]
    (A : ∀ n, J n → I n → ↥(cube e (P n)) → ℂ) {L : ℝ} (hL : 0 < L)
    (hP : Tendsto P l atTop)
    (hnorm : ∀ᶠ n in l, ∀ i, p n i ≠ ⊥ ∧
      (Ideal.absNorm (p n i) : ℝ) ≤ L * (P n : ℝ) ^ Module.finrank ℚ K)
    (hcop : ∀ᶠ n in l, Pairwise (fun i j => IsCoprime (p n i) (p n j)))
    (hA : ∀ᶠ n in l, ∀ j i x, ‖A n j i x‖ ≤ 1)
    (hM : Tendsto (fun n => Fintype.card (I n)) l atTop)
    (hJ : Tendsto (fun n => Real.log (Fintype.card (J n)) / Fintype.card (I n)) l (𝓝 0)) :
    Tendsto (fun n => 𝔼 z : 𝓞 K ⧸ (⨅ i, p n i),
      ⨆ j : J n, ‖𝔼 i : I n, 𝔼 x : ↥(cube e (P n)),
        (((if Quotient.out z + x.val ∈ p n i then (Ideal.absNorm (p n i) : ℝ) else 0)
          - 1 : ℝ) : ℂ) * A n j i x‖) l (𝓝 0) := by
  refine (ideal_erase e p A hL hP hnorm hA hM hJ).congr' ?_
  filter_upwards [hcop] with n h
  let E := (Ideal.quotientInfRingEquivPiQuotient (p n) h).toEquiv
  symm
  refine Fintype.expect_equiv E _ _ fun z => ?_
  have he : E z = fun i => Ideal.Quotient.mk (p n i) (Quotient.out z) :=
    (congrArg E (Ideal.Quotient.mk_out z)).symm
  simp only [he, markedCubeRow_mk]

end SarnakK
