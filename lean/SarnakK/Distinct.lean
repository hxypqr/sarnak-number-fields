module

public import SarnakK.Moment
public import SarnakK.CubeCount

/-!
# Distinct vertices suffice in the short-box moment

Two coincident vertices determine one of the neighbouring points from
the origin and all the other neighbours. A union bound and the lower
bound on the number of cubes show that all coincidences have vanishing
density. The normalization in the restricted sum is still the total
number of cubes.
-/

@[expose] public section

namespace SarnakK
open Filter Topology
open scoped NumberField Classical

variable {G : Type} [AddCommGroup G]

noncomputable def degenerateCubes (B : Finset G) (s : ℕ) :=
  (cubesIn B s).filter fun p => ¬ Function.Injective (cubeVertex B s p)

private noncomputable def collision (B : Finset G) (s : ℕ)
    (w : Finset (Fin s) × Finset (Fin s)) :=
  (cubesIn B s).filter fun p => ¬ w.1 ⊆ w.2 ∧ cubeVertex B s p w.1 = cubeVertex B s p w.2

private lemma collision_card (B : Finset G) (s : ℕ) (w : Finset (Fin s) × Finset (Fin s)) :
    (collision B s w).card ≤ B.card ^ s := by
  by_cases h : w.1 ⊆ w.2
  · simp [collision, h]
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp h
  let rest := Finset.univ.erase i
  let π (p : B × (Fin s → B)) : B × (rest → B) := (p.1, fun j => p.2 j.val)
  refine le_trans (b := (Finset.univ : Finset (B × (rest → B))).card)
    (Finset.card_le_card_of_injOn π (fun _ _ => Finset.mem_univ _) ?_) ?_
  · intro p hp q hq he
    have h₀ : p.1 = q.1 := congrArg Prod.fst he
    have hrest (j : Fin s) (hj : j ≠ i) : p.2 j = q.2 j :=
      congrFun (congrArg Prod.snd he) ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
    have heq (ω : Finset (Fin s)) (hω : i ∉ ω) :
        (∑ j ∈ ω, ((p.2 j : G) - (p.1 : G))) =
          ∑ j ∈ ω, ((q.2 j : G) - (q.1 : G)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [h₀, hrest j (fun hji => hω (hji ▸ hj))]
    refine Prod.ext h₀ (funext fun j => ?_)
    by_cases hj : j = i
    · subst j
      have h₁ := (Finset.mem_filter.mp hp).2.2
      have h₂ := (Finset.mem_filter.mp hq).2.2
      unfold cubeVertex at h₁ h₂
      rw [← Finset.add_sum_erase w.1 _ hi, heq _ (Finset.notMem_erase i w.1),
        heq _ hi', h₀] at h₁
      rw [← Finset.add_sum_erase w.1 _ hi] at h₂
      exact Subtype.ext (sub_left_inj.mp (add_right_cancel (add_left_cancel (h₁.trans h₂.symm))))
    · exact hrest j hj
  · have hs : 1 ≤ s := Nat.succ_le_of_lt ((Nat.zero_le i.val).trans_lt i.isLt)
    simp [rest, Finset.card_erase_of_mem, ← pow_succ', Nat.sub_add_cancel hs]

theorem degenerateCubes_card (B : Finset G) (s : ℕ) :
    (degenerateCubes B s).card ≤ 4 ^ s * B.card ^ s := by
  have hsub : degenerateCubes B s ⊆ Finset.univ.biUnion (collision B s) := by
    intro p hp
    obtain ⟨hp', hb⟩ := Finset.mem_filter.mp hp
    unfold Function.Injective at hb
    push Not at hb
    obtain ⟨ω, τ, he, hn⟩ := hb
    by_cases h : ω ⊆ τ
    · have h' : ¬ τ ⊆ ω := fun ht => hn (Finset.Subset.antisymm h ht)
      exact Finset.mem_biUnion.mpr ⟨(τ, ω), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hp', h', he.symm⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(ω, τ), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hp', h, he⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _
    (B.card ^ s) (fun w _ => collision_card B s w)).trans ?_)
  norm_num [← mul_pow]

theorem degenerateCubes_density {D : ℕ} (e : G ≃+ (Fin D → ℤ)) (hD : 0 < D) (s : ℕ) :
    Tendsto (fun h : ℕ => ((degenerateCubes (cube e h) s).card : ℝ) /
      ((cubesIn (cube e h) s).card : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hcount⟩ := cubeCount_lower e s
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ((4 : ℝ) ^ s * C / ε)
  filter_upwards [hcount, (card_cube_tendsto e hD).eventually (eventually_ge_atTop m)]
    with h hN hB
  let B := cube e h
  let N : ℝ := (cubesIn B s).card
  have hc : (B.card : ℝ) ^ (s + 1) ≤ C * N := hN
  have hlt : (4 : ℝ) ^ s * C / ε < B.card := hm.trans_le (Nat.cast_le.mpr hB)
  have hpos : 0 < (B.card : ℝ) := lt_trans (by positivity) hlt
  have hNpos : 0 < N := pos_of_mul_pos_right ((pow_pos hpos (s + 1)).trans_le hc) hC.le
  have hsmall := (div_lt_iff₀ hε).mp hlt
  have hu : ((degenerateCubes B s).card : ℝ) ≤ 4 ^ s * (B.card : ℝ) ^ s := by
    exact_mod_cast degenerateCubes_card B s
  change dist (((degenerateCubes B s).card : ℝ) / N) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  apply lt_of_mul_lt_mul_right _ hpos.le
  calc
    _ ≤ (4 : ℝ) ^ s * (B.card : ℝ) ^ s * B.card := mul_le_mul_of_nonneg_right hu hpos.le
    _ = 4 ^ s * (B.card : ℝ) ^ (s + 1) := by rw [pow_succ, mul_assoc]
    _ ≤ 4 ^ s * (C * N) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 4 ^ s * C * N := (mul_assoc _ _ _).symm
    _ < (B.card : ℝ) * ε * N := mul_lt_mul_of_pos_right hsmall hNpos
    _ = ε * N * B.card := by ring

variable {K : Type} [Field K] [NumberField K]

/-- The moment keeping only cubes with distinct vertices, divided by
the total number of cubes. -/
noncomputable def distinctMoment (e : Coordinates K) (s : ℕ) (L : ℝ) (h : ℕ) (X : ℝ) : ℝ :=
  (∑ p ∈ cubesIn (cube e h) s with Function.Injective (cubeVertex (cube e h) s p),
    ∑ n ∈ annulus K L X,
      ∏ ω : Finset (Fin s), weight .liouville (n + cubeVertex (cube e h) s p ω)) /
    ((cubesIn (cube e h) s).card : ℝ) / X ^ Module.finrank ℚ K

theorem distinctMoment_error (e : Coordinates K) (s : ℕ) (L : ℝ) (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ,
      |cubeMoment e s L h X - distinctMoment e s L h X| ≤
        ((degenerateCubes (cube e h) s).card : ℝ) / ((cubesIn (cube e h) s).card : ℝ) * C := by
  obtain ⟨C, hC, hcount⟩ := annulus_card_bound e L hL
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcount, eventually_gt_atTop (0 : ℝ)] with X hcard hX
  intro h
  let B := cube e h
  let N : ℝ := (cubesIn B s).card
  let W := X ^ Module.finrank ℚ K
  let F (p : B × (Fin s → B)) := ∑ n ∈ annulus K L X,
    ∏ ω : Finset (Fin s), weight .liouville (n + cubeVertex B s p ω)
  have hW : 0 < W := pow_pos hX _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have he : cubeMoment e s L h X - distinctMoment e s L h X =
      (∑ p ∈ degenerateCubes B s, F p) / N / W := by
    unfold cubeMoment distinctMoment
    rw [← sub_div, ← sub_div]
    congr 1
    congr 1
    exact sub_eq_iff_eq_add'.mpr (Finset.sum_filter_add_sum_filter_not (cubesIn B s)
      (fun p => Function.Injective (cubeVertex B s p)) F).symm
  have hF (p : B × (Fin s → B)) : |F p| ≤ C * W := by
    unfold F
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ annulus K L X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_weight_le_one _ _)
      _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hcard
  have hu : |∑ p ∈ degenerateCubes B s, F p| ≤ ((degenerateCubes B s).card : ℝ) * (C * W) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun p _ => hF p)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [he, abs_div, abs_div, abs_of_nonneg hN, abs_of_pos hW, div_le_iff₀ hW]
  refine (div_le_div_of_nonneg_right hu hN).trans_eq ?_
  change ((degenerateCubes B s).card : ℝ) * (C * W) / N =
    ((degenerateCubes B s).card : ℝ) / N * C * W
  ring

theorem cubeMoment_iff_distinctMoment (e : Coordinates K) (s : ℕ) {L : ℝ} (hL : 1 < L) :
    ShortBoxDecay (cubeMoment e s L) ↔ ShortBoxDecay (distinctMoment e s L) := by
  obtain ⟨C, _, hb⟩ := distinctMoment_error e s L hL
  have herr (h : ℕ → ℕ) (X : ℕ → ℝ) (hh : Tendsto h atTop atTop)
      (hX : Tendsto X atTop atTop) : Tendsto
      (fun i => cubeMoment e s L (h i) (X i) - distinctMoment e s L (h i) (X i))
      atTop (𝓝 0) := by
    have ht := ((degenerateCubes_density e Module.finrank_pos s).comp hh).mul_const C
    rw [zero_mul] at ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hX.eventually hb, ht.eventually (gt_mem_nhds hε)] with i hi hj
    rw [Real.dist_eq, sub_zero]
    exact (hi (h i)).trans_lt hj
  constructor
  · intro hM h X hh hX hslow
    simpa only [sub_sub_cancel, sub_zero] using
      (hM h X hh hX hslow).sub (herr h X hh hX)
  · intro hM h X hh hX hslow
    simpa only [sub_add_cancel, zero_add] using
      (herr h X hh hX).add (hM h X hh hX hslow)

theorem shortBoxInput_iff_distinctMoments (e : Coordinates K) :
    ShortBoxInput e ↔ ∀ s : ℕ, 2 ≤ s → ∀ L : ℝ, 1 < L → ShortBoxDecay (distinctMoment e s L) := by
  rw [shortBoxInput_iff_cubeMoments]
  exact ⟨fun hm s hs _ hL => (cubeMoment_iff_distinctMoment e s hL).mp (hm s hs _ hL),
    fun hd s hs _ hL => (cubeMoment_iff_distinctMoment e s hL).mpr (hd s hs _ hL)⟩

end SarnakK
