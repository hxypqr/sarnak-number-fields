module

public import SarnakK.ShortTransfer

/-!
# Finite models and uniform nets of observables

An arithmetic estimate for a fixed observable may still involve a supremum
over infinitely many polynomial maps and cutoffs. These choices are retained
inside the supremum. Only the observable is discretized, before the scales
are chosen. The transfer works for finite unions of different models.
-/

@[expose] public section
namespace SarnakK
open Filter Topology NumberField
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
variable {e : Coordinates K} {T : Set (𝓞 K → ℂ)}

def FixedTestDecay (e : Coordinates K) (T : Set (𝓞 K → ℂ)) : Prop :=
  ∀ L : ℝ, 1 < L → ShortBoxDecay (maximalAverage e T L)

/-- Members of the approximating finite family are themselves classes
of words. The classes may be infinite. -/
def HasTestNets (e : Coordinates K) (T : Set (𝓞 K → ℂ)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ S : Finset (Set (𝓞 K → ℂ)),
    (∀ U ∈ S, FixedTestDecay e U) ∧
    ∀ w : AdmissibleTests T, ∃ U ∈ S, ∃ z : AdmissibleTests U,
      ∀ i, ‖w.val i - z.val i‖ ≤ η

theorem HasTestNets.finite_union {ι : Type} [Fintype ι] {T : ι → Set (𝓞 K → ℂ)}
    (ht : ∀ j, HasTestNets e (T j)) : HasTestNets e (⋃ j, T j) := by
  intro η hη
  choose S hdec hcov using fun j => ht j η hη
  refine ⟨Finset.univ.biUnion S, ?_, ?_⟩
  · intro U hU
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hU
    exact hdec j U hj
  · intro w
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp w.property.1
    obtain ⟨U, hU, z, hz⟩ := hcov j ⟨w.val, hj, w.property.2⟩
    exact ⟨U, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hU⟩, z, hz⟩

section Templates
variable {Y : Type} [MetricSpace Y]

/-- A model on a compact metric space. The cutoff and the orbit may
vary freely within their classes after fixing an observable. -/
def orbitTests (A : Set (BoundedContinuousFunction Y ℂ)) (orbits : Set (𝓞 K → Y))
    (cutoffs : Set (𝓞 K → ℂ)) : Set (𝓞 K → ℂ) :=
  {w | ∃ f ∈ A, ∃ g ∈ orbits, ∃ c ∈ cutoffs,
    (∀ i, ‖c i‖ ≤ 1) ∧ ∀ i, w i = c i * f (g i)}

/-- Arzelà–Ascoli allows the individual estimates to depend on the
observable. The same finite list works simultaneously for all orbits. -/
theorem orbitTests_hasTestNets [CompactSpace Y] (A : Set (BoundedContinuousFunction Y ℂ))
    (orbits : Set (𝓞 K → Y)) (cutoffs : Set (𝓞 K → ℂ))
    (hb : ∀ f ∈ A, ∀ x, ‖f x‖ ≤ 1)
    (heq : Equicontinuous (fun f : A => fun x => f.val x))
    (hdec : ∀ f ∈ A, FixedTestDecay e (orbitTests {f} orbits cutoffs)) :
    HasTestNets e (orbitTests A orbits cutoffs) := by
  intro η hη
  have hcompact : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 1)
      (isCompact_closedBall _ _) A (fun f x hf => ?_) heq
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb f hf x
  obtain ⟨F, hFA, hfin, hcov⟩ := exists_finite_cover_balls_of_isCompact_closure hcompact hη
  let U := fun f : BoundedContinuousFunction Y ℂ => orbitTests {f} orbits cutoffs
  refine ⟨hfin.toFinset.image U, ?_, ?_⟩
  · intro V hV
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hV
    exact hdec f (hFA (hfin.mem_toFinset.mp hf))
  · intro w
    obtain ⟨f, hf, g, hg, c, hc, hc₁, hw⟩ := w.property.1
    obtain ⟨f', hf', hclose⟩ := Set.mem_iUnion₂.mp (hcov hf)
    let z := fun i => c i * f' (g i)
    have hz : z ∈ U f' := ⟨f', rfl, g, hg, c, hc, hc₁, fun _ => rfl⟩
    have hz₁ (i) : ‖z i‖ ≤ 1 := by
      unfold z
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc₁ i)).trans (hb f' (hFA hf') _)
    refine ⟨U f', Finset.mem_image.mpr ⟨f', hfin.mem_toFinset.mpr hf', rfl⟩, ⟨z, hz, hz₁⟩, ?_⟩
    intro i
    change ‖w.val i - c i * f' (g i)‖ ≤ η
    rw [hw, ← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hc₁ i)).trans ?_
    rw [← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist (g i)).trans (Metric.mem_ball.mp hclose).le

end Templates

theorem testCorrelation_approx (e : Coordinates K) (h : ℕ) (n : 𝓞 K)
    {w z : 𝓞 K → ℂ} {η : ℝ} (hη : 0 < η) (hw : ∀ i, ‖w i - z i‖ ≤ η) :
    testCorrelation e h n w ≤ η + testCorrelation e h n z := by
  unfold testCorrelation
  by_cases hz : (cube e h).card = 0
  · simpa [hz] using hη.le
  have hd : 0 < ((cube e h).card : ℝ) := by positivity
  let F := fun (v : 𝓞 K → ℂ) i => (weight .liouville (n+i) : ℂ) * v i
  let B := cube e h
  have hdiff : ‖(∑ i ∈ B, F w i) - ∑ i ∈ B, F z i‖ ≤ η * B.card := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ B, η := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold F
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (abs_weight_le_one _ _)).trans (hw i)
      _ = η * B.card := by simp [mul_comm]
  rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hd]
  exact (norm_sub_norm_le _ _).trans hdiff

lemma maximalTest_nonneg (e : Coordinates K) (T : Set (𝓞 K → ℂ)) (h : ℕ)
    (n : 𝓞 K) : 0 ≤ maximalTest e T h n := by
  unfold maximalTest
  exact Real.iSup_nonneg fun _ => by unfold testCorrelation; positivity

theorem fixedTestDecay_of_nets (hnet : HasTestNets e T) : FixedTestDecay e T := by
  intro L hL h X hh hX hslow
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, hC, hcount⟩ := annulus_card_bound e L hL
  let η := (ε / 2) / C
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨S, hdec, hcov⟩ := hnet η hη
  have ht : Tendsto (fun j => ∑ U ∈ S, maximalAverage e U L (h j) (X j))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum S (fun U hU => hdec U hU L hL h X hh hX hslow)
  filter_upwards [hX.eventually hcount, hX.eventually (eventually_gt_atTop (0 : ℝ)),
    ht.eventually (gt_mem_nhds (half_pos hε))] with j hj hpos htest
  let B := annulus K L (X j)
  let V := X j ^ Module.finrank ℚ K
  have hV : 0 < V := by unfold V; positivity
  have hb (n : 𝓞 K) : maximalTest e T (h j) n ≤
      η + ∑ U ∈ S, maximalTest e U (h j) n := by
    unfold maximalTest
    refine Real.iSup_le (fun w => ?_) (add_nonneg hη.le
      (Finset.sum_nonneg fun U _ => maximalTest_nonneg e U _ n))
    obtain ⟨U, hU, z, hz⟩ := hcov w
    refine (testCorrelation_approx e _ _ hη hz).trans (add_le_add le_rfl ?_)
    have hu : testCorrelation e (h j) n z.val ≤ maximalTest e U (h j) n := by
      refine le_ciSup (f := fun v : AdmissibleTests U => testCorrelation e (h j) n v.val) ?_ z
      exact ⟨1, by
        rintro _ ⟨v, rfl⟩
        exact testCorrelation_le_one _ _ _ v.val v.property.2⟩
    exact hu.trans (Finset.single_le_sum (f := fun W => maximalTest e W (h j) n)
      (fun W _ => maximalTest_nonneg e W _ _) hU)
  rw [Real.dist_eq, sub_zero]
  change |(∑ n ∈ B, maximalTest e T (h j) n) / V| < ε
  rw [abs_of_nonneg (div_nonneg
    (Finset.sum_nonneg fun _ _ => maximalTest_nonneg _ _ _ _) hV.le)]
  calc
    _ ≤ (∑ n ∈ B, (η + ∑ U ∈ S, maximalTest e U (h j) n)) / V :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => hb n) hV.le
    _ = (B.card : ℝ) * η / V + ∑ U ∈ S, maximalAverage e U L (h j) (X j) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm,
        add_div, Finset.sum_div]
      rfl
    _ < ε / 2 + ε / 2 := by
      refine add_lt_add_of_le_of_lt ?_ htest
      rw [div_le_iff₀ hV]
      refine (mul_le_mul_of_nonneg_right hj hη.le).trans_eq ?_
      change C * V * η = ε / 2 * V
      unfold η
      field_simp
    _ = ε := add_halves _

theorem shortBoxInput_of_nets {tests : ℕ → Set (𝓞 K → ℂ)}
    (hinv : DetectsLargeBoxes e tests) (hnet : ∀ k, HasTestNets e (tests k)) :
    ShortBoxInput e :=
  shortBoxInput_of_tests hinv (fun k => fixedTestDecay_of_nets (hnet k))

end SarnakK
