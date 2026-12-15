module

public import SarnakK.Distinct
public import SarnakK.OuterBox
public import SarnakK.Core

/-!
# Even correlations imply iterated local uniformity

For fixed side length, distinct cubes involve just finitely many ordinary
correlations. The sum over all cubes is nonnegative pointwise in the
centre, so the annulus can be enlarged to a Jordan region. Coincident
vertices are then negligible as the side length grows. This proof keeps
the two limits in the indicated order.
-/

@[expose] public section

namespace SarnakK
open Filter Topology MeasureTheory
open scoped NumberField Classical

section Finite

variable {G : Type} [AddCommGroup G] {A : ℝ → Finset G} {W : ℝ → ℝ} {a : G → ℝ}

theorem EvenCorrelations.distinct_cube (hc : EvenCorrelations A W a) (B : Finset G)
    {s : ℕ} (hs : 0 < s) (p : B × (Fin s → B)) (hp : Function.Injective (cubeVertex B s p)) :
    Tendsto (fun X => (∑ n ∈ A X, ∏ ω : Finset (Fin s), a (n + cubeVertex B s p ω)) /
      W X) atTop (𝓝 0) := by
  let S := Finset.univ.image (cubeVertex B s p)
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  have hcard : S.card = 2 ^ s := by
    unfold S
    rw [Finset.card_image_of_injective _ hp]
    simp
  have he : Even S.card := by
    rw [hcard]
    exact even_two.pow_of_ne_zero hs.ne'
  simpa only [S, Finset.prod_image hp.injOn] using hc S hS he

private lemma average_upper (B : Finset G) (s : ℕ) (hB : B.Nonempty)
    (F : B × (Fin s → B) → ℝ) {C η : ℝ} (hη : 0 < η)
    (hF : ∀ p, F p ≤ C)
    (hsmall : ∀ p ∈ cubesIn B s, Function.Injective (cubeVertex B s p) → F p ≤ η) :
    (∑ p ∈ cubesIn B s, F p) / ((cubesIn B s).card : ℝ) ≤
      η + ((degenerateCubes B s).card : ℝ) / ((cubesIn B s).card : ℝ) * C := by
  have hN : 0 < ((cubesIn B s).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (cubesIn_nonempty hB s)
  have hb : (∑ p ∈ cubesIn B s, F p) ≤
      ∑ p ∈ cubesIn B s, (η + if ¬Function.Injective (cubeVertex B s p) then C else 0) := by
    refine Finset.sum_le_sum fun p hp => ?_
    by_cases h : Function.Injective (cubeVertex B s p)
    · simpa [h] using hsmall p hp h
    · simpa [h] using (hF p).trans (le_add_of_nonneg_left hη.le)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hb
  refine (div_le_div_of_nonneg_right hb hN.le).trans_eq ?_
  unfold degenerateCubes
  field_simp <;> ring

theorem EvenCorrelations.cube_upper (hc : EvenCorrelations A W a)
    (ha : ∀ n, |a n| ≤ 1) (reg : RegularWindows A W) (B : ℕ → Finset G)
    (hne : ∀ᶠ h in atTop, (B h).Nonempty) {s : ℕ} (hs : 0 < s)
    (hd : Tendsto (fun h => ((degenerateCubes (B h) s).card : ℝ) /
      ((cubesIn (B h) s).card : ℝ)) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in atTop, ∀ᶠ X in atTop,
      (∑ p ∈ cubesIn (B h) s, ∑ n ∈ A X, ∏ ω : Finset (Fin s), a (n + cubeVertex (B h) s p ω)) /
        ((cubesIn (B h) s).card : ℝ) / W X < ε := by
  obtain ⟨C, _, hcard⟩ := reg.mass
  have ht := hd.mul_const C
  rw [zero_mul] at ht
  filter_upwards [hne, ht.eventually (gt_mem_nhds (half_pos hε))] with h hB hbad
  let F (X : ℝ) (p : B h × (Fin s → B h)) :=
    (∑ n ∈ A X, ∏ ω : Finset (Fin s), a (n + cubeVertex (B h) s p ω)) / W X
  have hsmall : ∀ᶠ X in atTop, ∀ p ∈ cubesIn (B h) s,
      Function.Injective (cubeVertex (B h) s p) → F X p ≤ ε / 2 := by
    refine (eventually_all_finset _).mpr fun p _ => ?_
    by_cases hp : Function.Injective (cubeVertex (B h) s p)
    · exact ((hc.distinct_cube (B h) hs p hp).eventually (gt_mem_nhds (half_pos hε))).mono
        fun _ ht _ => le_of_lt ht
    · exact Eventually.of_forall fun _ hi => (hp hi).elim
  filter_upwards [reg.pos, hcard, hsmall] with X hW hmass hX
  have hF (p : B h × (Fin s → B h)) : F X p ≤ C := by
    unfold F
    rw [div_le_iff₀ hW]
    calc
      _ ≤ ∑ _n ∈ A X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        refine (le_abs_self _).trans ?_
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => ha _)
      _ ≤ _ := by simpa using hmass
  rw [div_right_comm, Finset.sum_div]
  exact (average_upper (B h) s hB (F X) (half_pos hε) hF hX).trans_lt
    ((add_lt_add_right hbad (ε / 2)).trans_eq (add_halves ε))

end Finite

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}

/-- The iterated estimate for unrooted moments follows from the ordinary
even correlations on one enclosing region. -/
theorem EvenLiouville.cubeMoment_upper (hc : EvenLiouville e)
    {s : ℕ} (hs : 0 < s) {L : ℝ} (hL : 1 < L) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in atTop, ∀ᶠ X in atTop, cubeMoment e s L h X < ε := by
  obtain ⟨Ω, hΩ, hb, hcover⟩ := annulus_cover e L hL
  have hne : ∀ᶠ h : ℕ in atTop, (cube e h).Nonempty := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with h hh
    rw [← Finset.card_pos, card_cube]
    exact pow_pos hh _
  have hm := (hc Ω hΩ hb).cube_upper (abs_weight_le_one _) (regular_region e Ω hΩ hb)
    (cube e) hne hs (degenerateCubes_density e Module.finrank_pos s) ε hε
  filter_upwards [hm] with h hh
  filter_upwards [hh, hcover, eventually_gt_atTop (0 : ℝ)] with X hsmall hsub hX
  refine lt_of_le_of_lt ?_ hsmall
  unfold cubeMoment
  apply div_le_div_of_nonneg_right _ (pow_pos hX _).le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.sum_comm, Finset.sum_comm (s := cubesIn (cube e h) s)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => cube_sum_nonneg (cube e h) hs (fun i => weight .liouville (n + i)))

/-- Ordinary even Liouville correlations imply the iterated local
estimate. This converse does not assert a power threshold for X. -/
theorem localUniformity_of_evenLiouville (hc : EvenLiouville e) : LocalUniformity e := by
  intro s hs L hL ε hε
  have hs' : 0 < s := by omega
  obtain ⟨C, hC, hb⟩ := cubeMoment_bounds e hs' hL
  let δ := ε / 2 / C
  let k : ℕ := 2 ^ s - 1
  have hδ : 0 < δ := by unfold δ; positivity
  have he : C * δ = ε / 2 := mul_div_cancel₀ _ hC.ne'
  filter_upwards [hc.cubeMoment_upper hs' hL (ε / 2 * δ ^ k) (by positivity)] with h hh
  filter_upwards [hb, hh] with X hx hm
  obtain ⟨h₀, h₁, h₂⟩ := hx h δ hδ
  rw [abs_of_nonneg (h₀.trans h₁)]
  refine h₂.trans_lt ?_
  rw [he]
  exact (add_lt_add_right ((div_lt_iff₀ (pow_pos hδ k)).mpr hm) (ε / 2)).trans_eq
    (add_halves ε)

theorem localUniformity_of_ordinaryChowla (h : OrdinaryChowla e) : LocalUniformity e :=
  localUniformity_of_evenLiouville ((ordinary_iff_even e).mp h)

end SarnakK
