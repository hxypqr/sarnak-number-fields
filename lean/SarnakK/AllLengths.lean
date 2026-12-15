module

public import SarnakK.Localization
public import SarnakK.MovingCover
public import SarnakK.CylinderRecovery

/-!
# All lengths over a number field

For each order, annulus and tolerance, it suffices to find one positive
integer side with small average at every sufficiently large real scale.
The resulting conclusion is uniform over *all* larger sides H ≤ X.
The proof uses the small-side estimate on a larger annulus, chosen
after the tolerance. Points close to any archimedean coordinate
hyperplane are removed by the lattice tail bound.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

def FixedSide (e : Coordinates K) (s : ℕ) : Prop :=
  ∀ L : ℝ, 1 < L → ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, 0 < h ∧
    ∀ᶠ X : ℝ in atTop, |localAverage e s L h X| < ε

def AllLengths (e : Coordinates K) (s : ℕ) : Prop :=
  ∀ L : ℝ, 1 < L → ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    ∀ X : ℝ, (H : ℝ) ≤ X → |localAverage e s L H X| < ε

/-- The small box may be selected separately for each bounded region. -/
theorem FixedSide.region {e : Coordinates K} {s : ℕ} (hs : 0 < s) (h : FixedSide e s)
    (Ω : Set (Fin (Module.finrank ℚ K) → ℝ)) (hΩ : Bornology.IsBounded Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ X : ℝ in atTop,
      (∑ n ∈ SarnakK.region e Ω X, boxUniformity (cube e k) s
        (fun x => weight .liouville (n+x))) < ε * X ^ Module.finrank ℚ K := by
  obtain ⟨L,ht,hL⟩ := ((annulus_tail e Ω hΩ (ε/2) (half_pos hε)).and
    (eventually_gt_atTop (1:ℝ))).exists
  obtain ⟨k,hk,hsmall⟩ := h L hL (ε/2) (half_pos hε)
  refine ⟨k,hk,?_⟩
  filter_upwards [ht,hsmall,eventually_gt_atTop (0:ℝ)] with X htail hx hX
  let A := SarnakK.region e Ω X
  let B := annulus K L X
  let u (n : 𝓞 K) := boxUniformity (cube e k) s (fun x => weight .liouville (n+x))
  let V := X ^ Module.finrank ℚ K
  have hmain : ∑ n ∈ B, u n < ε/2 * V :=
    (div_lt_iff₀ (pow_pos hX _)).mp ((le_abs_self _).trans_lt hx)
  have h₀ (n) : 0 ≤ u n := boxUniformity_nonneg _ hs _
  have h₁ (n) : u n ≤ 1 := (le_abs_self _).trans
    (boxUniformity_abs_le_one _ s _ (fun _ => abs_weight_le_one _ _))
  have hlost : ∑ n ∈ A \ B, u n ≤ ε/2 * V := by
    refine (Finset.sum_le_sum (fun n _ => h₁ n)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact htail
  have hsub : A ⊆ (A \ B) ∪ B := by
    intro x hx'
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_right _ hxB
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx',hxB⟩)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => h₀ n)).trans_lt ?_
  have hdisj : Disjoint (A \ B) B := Finset.disjoint_left.mpr
    (fun _ ha hb => (Finset.mem_sdiff.mp ha).2 hb)
  rw [Finset.sum_union hdisj]
  exact (add_lt_add_of_le_of_lt hlost hmain).trans_eq (by unfold V; ring)

/-- Uniformity for every sufficiently large side, up to the real cutoff. -/
theorem FixedSide.allLengths {e : Coordinates K} {s : ℕ} (hs : 0 < s)
    (h : FixedSide e s) : AllLengths e s := by
  intro L hL ε hε
  obtain ⟨B,hB,hcard⟩ := annulus_card_bound e L hL
  obtain ⟨A,hA,hroot⟩ := cubeMoment_bounds e hs hL
  obtain ⟨C,hC,hlocal⟩ := localize_cube e s hs
  obtain ⟨Ω,hΩ,hcov⟩ := moving_cover e L hL
  let τ := ε / 2 / A
  let η := ε / 2 * τ ^ (2 ^ s - 1 : ℕ)
  let δ := η / 2 / B
  have hτ : 0 < τ := by unfold τ; positivity
  have hη : 0 < η := by unfold η; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk,hreg⟩ := h.region hs Ω hΩ (show 0 < η/2/C by positivity)
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1
    (hreg.and (hcov.and (hcard.and (hroot.and (eventually_gt_atTop (0:ℝ))))))
  filter_upwards [hlocal k hk δ hδ, eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X₀)] with H hloc hH hlarge
  intro X hX
  obtain ⟨hsmall,hslide,hcount,hr,hpos⟩ := hX₀ X (le_trans hlarge hX)
  let V := X ^ Module.finrank ℚ K
  let S := annulus K L X
  let u (n : 𝓞 K) := boxUniformity (cube e k) s (fun x => weight .liouville (n+x))
  let U (n : 𝓞 K) := boxUniformity (cube e H) s (fun x => weight .liouville (n+x))
  have hu (n) : 0 ≤ u n := boxUniformity_nonneg _ hs _
  have hpoint (n : 𝓞 K) : U n ^ (2^s : ℕ) ≤ C * (𝔼 t ∈ cube e H, u (n+t)) + δ := by
    simpa only [U, u, add_assoc] using
      hloc (fun x => weight .liouville (n+x)) (fun _ => abs_weight_le_one _ _)
  have hsum := Finset.sum_le_sum (s := S) (fun n _ => hpoint n)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  have ht : cubeMoment e s L H X < η := by
    rw [cubeMoment_eq e hs, div_lt_iff₀ (pow_pos hpos _)]
    have h₁ : C * (∑ n ∈ S, 𝔼 t ∈ cube e H, u (n+t)) < η / 2 * V := by
      refine (mul_lt_mul_of_pos_left ((hslide H hH hX u hu).trans_lt hsmall) hC).trans_eq ?_
      change C * (η / 2 / C * V) = η / 2 * V
      rw [← mul_assoc, mul_div_cancel₀ _ hC.ne']
    have h₂ : (S.card : ℝ) * δ ≤ η / 2 * V := by
      refine (mul_le_mul_of_nonneg_right hcount hδ.le).trans_eq ?_
      change B * V * (η / 2 / B) = η / 2 * V
      field_simp
    exact hsum.trans_lt ((add_lt_add_of_lt_of_le h₁ h₂).trans_eq (by unfold V; ring))
  obtain ⟨h₀,h₁,h₂⟩ := hr H τ hτ
  rw [abs_of_nonneg (h₀.trans h₁)]
  refine h₂.trans_lt ?_
  rw [show A * τ = ε/2 from mul_div_cancel₀ _ hA.ne']
  exact (add_lt_add_right ((div_lt_iff₀ (pow_pos hτ _)).mpr ht) (ε/2)).trans_eq (add_halves ε)

theorem AllLengths.regular {e : Coordinates K} {s : ℕ} (h : AllLengths e s) (L : ℝ)
    (hL : 1 < L) : RegularLocal (localAverage e s L) := by
  intro ε hε
  filter_upwards [h L hL ε hε] with H hH
  exact (eventually_ge_atTop (H : ℝ)).mono fun X hX => hH X hX

theorem fixedSide_iff_allLengths (e : Coordinates K) {s : ℕ} (hs : 0 < s) :
    FixedSide e s ↔ AllLengths e s := by
  refine ⟨fun h => h.allLengths hs, ?_⟩
  intro h L hL ε hε
  obtain ⟨k,ht,hk⟩ := ((h.regular L hL ε hε).and (eventually_gt_atTop (0:ℕ))).exists
  exact ⟨k,hk,ht⟩

theorem shortBoxInput_iff_fixedSide (e : Coordinates K) :
    ShortBoxInput e ↔ ∀ s : ℕ, 2 ≤ s → FixedSide e s := by
  rw [shortBoxInput_iff_local]
  constructor
  · intro h s hs L hL ε hε
    obtain ⟨k,ht,hk⟩ := ((h s hs L hL ε hε).and (eventually_gt_atTop (0:ℕ))).exists
    exact ⟨k,hk,ht⟩
  · intro h s hs
    exact ((h s hs).allLengths (by omega)).regular

theorem allLengths_of_even {e : Coordinates K} (h : EvenLiouville e) (s : ℕ) (hs : 2 ≤ s) :
    AllLengths e s :=
  ((shortBoxInput_iff_fixedSide e).mp (shortBoxInput_of_even h) s hs).allLengths (by omega)

/-- A sufficient pair of arithmetic statements, both explicit hypotheses. -/
theorem both_of_fixed_and_cylinders
    (hf : Hecke.Hypothesis K → ∀ e : Coordinates K, ∀ s : ℕ, 2 ≤ s → FixedSide e s)
    (hc : CylinderRecovery K) : Theorem12 K ∧ Theorem11 K :=
  both_of_short_and_cylinders (fun hK e => (shortBoxInput_iff_fixedSide e).mpr (hf hK e)) hc

end SarnakK
