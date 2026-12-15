module

public import SarnakK.LocalDual
public import SarnakK.GlobalDual
public import SarnakK.CubeSlide
public import SarnakK.AnnulusSlide
public import SarnakK.ArithmeticMain

/-!
# Joint short-box decay from iterated local uniformity

Only the origin of the large cube is localized. Group the other vertices
by a direction they contain. The supported generalized von Neumann
inequality charges differences in the small cube, independently of the
large torus. The small side is fixed before the other two scales grow.

In particular the joint short-box estimate and ordinary correlations
are no longer separated by a question of exchanging the two limits.
The implication from local uniformity to multiple correlations remains
a separate arithmetic problem.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

/-- A deterministic localization bound for every one-bounded real word. -/
theorem localize_cube (e : Coordinates K) (s : ℕ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ), 0 < h → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ H : ℕ in atTop, ∀ f : 𝓞 K → ℝ, (∀ x, |f x| ≤ 1) →
      boxUniformity (cube e H) s f ^ (2^s : ℕ) ≤
        C * (𝔼 t ∈ cube e H, boxUniformity (cube e h) s (fun x => f (t+x))) + ε := by
  let D := Module.finrank ℚ K
  let B := (2*((s:ℝ)+1)) ^ (D * (s+1))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B * 2^D, by positivity, fun h hh ε hε => ?_⟩
  filter_upwards [cube_slide e hh (div_pos hε hB), eventually_ge_atTop h] with H hslide hle
  intro f hf
  have hH := hh.trans_le hle
  let _ : Fintype (ModRing K (2*H)) :=
    @Fintype.ofFinite _ (modRing_finite K (by positivity : 0 < 2*H))
  obtain ⟨g,hg,hmain⟩ := global_dual e s hs hH f hf
  let u (x : 𝓞 K) := f x * dualCube s g (reduceMod K (2*H) x)
  have hu (x : 𝓞 K) : |u x| ≤ 1 := by
    rw [show u x = f x * dualCube s g (reduceMod K (2*H) x) from rfl, abs_mul]
    exact (mul_le_mul (hf x) (dualCube_bound s g hg _) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  have hloc (t : 𝓞 K) :
      (𝔼 x ∈ cube e h, u (t+x)) ≤
        2^D * boxUniformity (cube e h) s (fun x => f (t+x)) := by
    simp only [u, map_add, dualCube_translate]
    exact (le_abs_self _).trans (local_dual e s hs hh hle (fun x => f (t+x))
      (fun y => g (reduceMod K (2*H) t + y)) (fun _ => hg _))
  have hav := Finset.expect_le_expect (s := cube e H) (fun t _ => hloc t)
  rw [← Finset.mul_expect] at hav
  refine hmain.trans ((mul_le_mul_of_nonneg_left
    ((hslide u hu).trans (add_le_add hav le_rfl)) hB.le).trans ?_)
  rw [mul_add, mul_div_cancel₀ _ hB.ne', ← mul_assoc]

/-- Only regular local decay on a doubled annulus at the very same
order s is needed. -/
theorem shortBoxDecay_of_regular (e : Coordinates K) {s : ℕ} (hs : 0 < s)
    {L : ℝ} (hL : 1 < L) (hreg : RegularLocal (localAverage e s (2*L))) :
    ShortBoxDecay (localAverage e s L) := by
  apply (shortBoxDecay_iff_cubeMoment e hs hL).mpr
  intro H X hh hx hp
  obtain ⟨B,hB,hcard⟩ := annulus_card_bound e L hL
  obtain ⟨C,hC,hlocal⟩ := localize_cube e s hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 2 / B
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨h,hsmall,hh'⟩ := ((hreg (ε/2/C) (by positivity)).and
    (eventually_gt_atTop (0:ℕ))).exists
  filter_upwards [hh.eventually (hlocal h hh' δ hδ), hx.eventually hsmall,
    annulus_slide_sum e hL hh hx hp, hx.eventually hcard, hx.eventually (eventually_gt_atTop 0)]
    with i hi hlim hslide hcount hX
  let V := X i ^ Module.finrank ℚ K
  have hV : 0 < V := pow_pos hX _
  let S := annulus K L (X i)
  let u (n : 𝓞 K) := boxUniformity (cube e h) s (fun x => weight .liouville (n+x))
  let U (n : 𝓞 K) := boxUniformity (cube e (H i)) s (fun x => weight .liouville (n+x))
  have hu (n) : 0 ≤ u n := boxUniformity_nonneg _ hs _
  have hu' (n) : 0 ≤ U n := boxUniformity_nonneg _ hs _
  have hpoint (n : 𝓞 K) : U n ^ (2^s : ℕ) ≤ C * (𝔼 t ∈ cube e (H i), u (n+t)) + δ := by
    simpa only [U, u, add_assoc] using
      hi (fun x => weight .liouville (n+x)) (fun _ => abs_weight_le_one _ _)
  have hsum := Finset.sum_le_sum (s := S) (fun n _ => hpoint n)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  have hfirst : C * (∑ n ∈ annulus K (2*L) (X i), u n) / V < ε / 2 := by
    rw [mul_div_assoc, mul_comm, ← lt_div_iff₀ hC]
    exact (le_abs_self _).trans_lt hlim
  have hlast : (S.card : ℝ) * δ / V ≤ ε / 2 := by
    apply (div_le_iff₀ hV).mpr
    refine (mul_le_mul_of_nonneg_right hcount hδ.le).trans_eq ?_
    change B * V * (ε / 2 / B) = ε / 2 * V
    field_simp
  rw [Real.dist_eq, sub_zero, cubeMoment_eq e hs]
  change |(∑ n ∈ S, U n ^ (2^s : ℕ)) / V| < ε
  rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun n _ =>
    pow_nonneg (hu' n) _) hV.le)]
  refine (div_le_div_of_nonneg_right
    (hsum.trans (add_le_add (mul_le_mul_of_nonneg_left (hslide u hu) hC.le) le_rfl)) hV.le).trans_lt ?_
  rw [add_div]
  exact (add_lt_add_of_lt_of_le hfirst hlast).trans_eq (add_halves ε)

theorem LocalUniformity.shortBoxInput {e : Coordinates K} (h : LocalUniformity e) :
    ShortBoxInput e :=
  fun s hs L hL => shortBoxDecay_of_regular e (by omega) hL (h s hs (2*L) (by linarith))

theorem shortBoxInput_iff_local (e : Coordinates K) :
    ShortBoxInput e ↔ LocalUniformity e :=
  ⟨localUniformity_of_shortBoxInput, LocalUniformity.shortBoxInput⟩

theorem shortBoxInput_of_even {e : Coordinates K} (h : EvenLiouville e) :
    ShortBoxInput e :=
  (localUniformity_of_evenLiouville h).shortBoxInput

theorem shortBoxTarget_of_theorem12 (h : Theorem12 K) : ShortBoxTarget K :=
  fun hK e => (localUniformity_of_ordinaryChowla (h hK e)).shortBoxInput

end SarnakK
