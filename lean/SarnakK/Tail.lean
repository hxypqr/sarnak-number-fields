module

public import SarnakK.Packing

/-!
# Square-divisor tails over a number field

The linear ideal-counting theorem implies the tail bound for the
Dedekind zeta series at two by a finite dyadic argument. For each bad
point, select one square divisor. Its ideal need not be principal.
-/

@[expose] public section
namespace SarnakK

open Filter Topology
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma ideal_count_upper (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ F : Finset (Ideal (𝓞 K)),
      (∀ I ∈ F, Ideal.absNorm I ≤ m) → (F.card : ℝ) ≤ C * m := by
  let c := NumberField.dedekindZeta_residue K
  have hc : 0 < c := NumberField.dedekindZeta_residue_pos K
  have hlim : Tendsto
      (fun m : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ m} : ℝ) / (m : ℝ))
      atTop (𝓝 c) := by
    simpa only [Function.comp_def, Nat.cast_le, c, NumberField.dedekindZeta_residue] using!
      (NumberField.Ideal.tendsto_norm_le_div_atTop K).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨c+1, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hlim.eventually (gt_mem_nhds (show c < c+1 by linarith))] with m hm hcount
  intro F hF
  have hfinite := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) m
  have hcard : F.card ≤ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ m} := by
    let _ : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ m} := hfinite
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun I : F => ⟨I.val, hF _ I.property⟩) ?_
    intro x y h
    apply Subtype.ext
    exact congrArg (fun J : {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ m} => J.val) h
  exact (Nat.cast_le.mpr hcard).trans ((div_lt_iff₀ (by positivity : (0:ℝ) < m)).mp hcount).le

/-- Dyadic decomposition above m. The induction parameter bounds the
excess of the largest norm over the current lower cutoff. -/
private lemma dyadic_square_sum {C : ℝ} (hC : 0 < C) {M : ℕ}
    (hcount : ∀ q : ℕ, M ≤ q → ∀ F : Finset (Ideal (𝓞 K)),
      (∀ I ∈ F, Ideal.absNorm I ≤ q) → (F.card : ℝ) ≤ C * q)
    (N m : ℕ) (hm : 0 < m) (hM : M ≤ m) (F : Finset (Ideal (𝓞 K)))
    (hF : ∀ I ∈ F, m < Ideal.absNorm I ∧ Ideal.absNorm I ≤ m + N) :
    (∑ I ∈ F, 1 / (Ideal.absNorm I : ℝ) ^ 2) ≤ 4 * C / m := by
  induction N generalizing m F with
  | zero =>
    have h : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun I hI => by
      have := hF I hI
      omega
    rw [h, Finset.sum_empty]
    positivity
  | succ N ih =>
    let p (I : Ideal (𝓞 K)) := Ideal.absNorm I ≤ 2 * m
    have hcard : ((F.filter p).card : ℝ) ≤ C * ((2 * m : ℕ) : ℝ) :=
      hcount (2*m) (by omega) _ (fun _ hI => (Finset.mem_filter.mp hI).2)
    have hhigh : (∑ I ∈ F.filter (fun I => ¬ p I), 1 / (Ideal.absNorm I : ℝ) ^ 2) ≤
        4 * C / ((2 * m : ℕ) : ℝ) := by
      apply ih (2*m) (by omega) (by omega)
      intro I hI
      obtain ⟨hI', hp⟩ := Finset.mem_filter.mp hI
      have := hF I hI'
      exact ⟨lt_of_not_ge hp, by omega⟩
    rw [← Finset.sum_filter_add_sum_filter_not F p]
    have hlow : (∑ I ∈ F.filter p, 1 / (Ideal.absNorm I : ℝ) ^ 2) ≤
        C * ((2 * m : ℕ) : ℝ) * (1 / (m : ℝ) ^ 2) := by
      calc
        _ ≤ ∑ _I ∈ F.filter p, 1 / (m : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun I hI => ?_
          have hle : (m : ℝ) ≤ Ideal.absNorm I :=
            Nat.cast_le.mpr (hF I (Finset.mem_filter.mp hI).1).1.le
          exact one_div_le_one_div_of_le (by positivity) (by gcongr)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
    refine (add_le_add hlow hhigh).trans_eq ?_
    push_cast
    field_simp
    ring

/-- A bound uniform over all finite subsums outside an increasing finite cutoff. -/
theorem ideal_square_tail (K : Type) [Field K] [NumberField K] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ P : Finset (Ideal (𝓞 K)) in atTop, ∀ F : Finset (Ideal (𝓞 K)),
      (∀ I ∈ F, I ∉ P) → (∑ I ∈ F, 1 / (Ideal.absNorm I : ℝ) ^ 2) ≤ ε := by
  obtain ⟨C, hC, hcount⟩ := ideal_count_upper K
  obtain ⟨M, hM⟩ := eventually_atTop.mp hcount
  obtain ⟨L, hL⟩ := exists_nat_gt (4 * C / ε)
  let m := max M (L + 1)
  have hm : 0 < m := (Nat.succ_pos L).trans_le (le_max_right _ _)
  have hlarge : 4 * C / ε < (m : ℝ) :=
    hL.trans_le (Nat.cast_le.mpr ((Nat.le_succ L).trans (le_max_right _ _)))
  have he : 4 * C / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity : 0 < (m : ℝ)), mul_comm ε]
    exact ((div_lt_iff₀ hε).mp hlarge).le
  let P₀ := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) m).toFinset
  filter_upwards [eventually_ge_atTop P₀] with P hP
  intro F hF
  refine (dyadic_square_sum hC hM (F.sup (fun I => Ideal.absNorm I)) m hm
    (le_max_left _ _) F ?_).trans he
  intro I hI
  have hnorm : m < Ideal.absNorm I := by
    by_contra! hle
    have hmem : I ∈ P₀ := by
      unfold P₀
      rw [Set.Finite.mem_toFinset]
      exact hle
    exact hF I hI (hP hmem)
  exact ⟨hnorm, (Finset.le_sup (f := fun J => Ideal.absNorm J) hI).trans
    (Nat.le_add_left _ _)⟩

/-- Absolute convergence of the ideal series at two. The zero ideal
contributes zero by the usual Lean convention for division by zero. -/
theorem summable_ideal_inverse_square (K : Type) [Field K] [NumberField K] :
    Summable (fun I : Ideal (𝓞 K) => 1 / (Ideal.absNorm I : ℝ) ^ 2) := by
  refine summable_iff_vanishing_norm.mpr fun ε he => ?_
  obtain ⟨P, hP⟩ := (ideal_square_tail K (ε/2) (half_pos he)).exists
  refine ⟨P, fun F hF => ?_⟩
  have h0 : 0 ≤ ∑ I ∈ F, 1 / (Ideal.absNorm I : ℝ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact (hP F (fun _ hI => Finset.disjoint_left.mp hF hI)).trans_lt (half_lt_self he)

/-- Uniform tail estimate for the squarefree sieve on a nonconstant affine form.
Zeros of the form are excluded because every ideal divides zero. -/
theorem square_tail (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))
    (hΩ : Bornology.IsBounded Ω) (a b : 𝓞 K) (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ P : Finset (Ideal (𝓞 K)) in atTop, ∀ᶠ R : ℝ in atTop,
      (((region e Ω R).filter (fun n => a*n+b ≠ 0 ∧
        ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ I ≠ 1 ∧ I ∉ P ∧ a*n+b ∈ I ^ 2)).card : ℝ) ≤
          ε * R ^ Module.finrank ℚ K := by
  obtain ⟨C, hC, hpack⟩ := ideal_packing e Ω hΩ a b ha
  filter_upwards [ideal_square_tail K (ε / C) (div_pos hε hC)] with P htail
  filter_upwards [hpack, eventually_gt_atTop (0 : ℝ)] with R hR hpos
  let A := region e Ω R
  let S := A.filter (fun n => a*n+b ≠ 0 ∧
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ I ≠ 1 ∧ I ∉ P ∧ a*n+b ∈ I ^ 2)
  let U (I : Ideal (𝓞 K)) := A.filter (fun n => a*n+b ≠ 0 ∧ a*n+b ∈ I ^ 2)
  have hex : ∀ n : S, ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ I ∉ P ∧ n.val ∈ U I := by
    intro n
    obtain ⟨hn, hx, I, hnz, _, hout, hi⟩ := Finset.mem_filter.mp n.property
    exact ⟨I, hnz, hout, Finset.mem_filter.mpr ⟨hn, hx, hi⟩⟩
  choose J hj using hex
  let F := Finset.univ.image J
  have hgood (I : Ideal (𝓞 K)) (hI : I ∈ F) : I ≠ ⊥ ∧ I ∉ P := by
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨(hj n).1, (hj n).2.1⟩
  have hsub : S ⊆ F.biUnion U := by
    intro n hn
    let x : S := ⟨n, hn⟩
    exact Finset.mem_biUnion.mpr
      ⟨J x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, (hj x).2.2⟩
  have hbound : S.card ≤ ∑ I ∈ F, (U I).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  let V := R ^ Module.finrank ℚ K
  have hV : 0 < V := pow_pos hpos _
  calc
    (S.card : ℝ) ≤ ∑ I ∈ F, ((U I).card : ℝ) := by exact_mod_cast hbound
    _ ≤ ∑ I ∈ F, C * V * (1 / (Ideal.absNorm I : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun I hI => ?_
      have hnz : I ^ 2 ≠ ⊥ := by
        rw [← Ideal.zero_eq_bot]
        exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact (hgood I hI).1)
      have h := hR (I ^ 2) hnz
      rw [map_pow, Nat.cast_pow] at h
      rw [← mul_div_assoc, mul_one]
      exact h
    _ = C * V * (∑ I ∈ F, 1 / (Ideal.absNorm I : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * V * (ε / C) :=
      mul_le_mul_of_nonneg_left (htail F (fun I hI => (hgood I hI).2)) (mul_pos hC hV).le
    _ = ε * V := by
      rw [mul_comm C V, mul_assoc, mul_div_cancel₀ _ hC.ne', mul_comm]

end SarnakK
