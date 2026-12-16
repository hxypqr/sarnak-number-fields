module

public import SarnakK.SignBridgeLocal
public import SarnakK.SignBridgeArithmetic
public import SarnakK.PrimeTransfer
public import SarnakK.Net

/-!
# Weighted cancellation after the change of length

Dividing by a prime changes X to X/P. The factor P^[K:ℚ] from
the mark cancels the change of volume. The finite set of backward
shifts stays in a fixed enlargement of the lowered annulus. Thus the
unweighted local maximum controls all choices of a longer test at once.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField
open scoped Classical NumberField BigOperators

variable {K : Type} [Field K] [NumberField K]

theorem sign_annulus_sub (C : Finset (𝓞 K)) {L : ℝ} (hL : 1 < L) :
    ∀ᶠ X : ℝ in atTop, ∀ x ∈ annulus K L X, ∀ i ∈ C, x-i ∈ annulus K (2*L) X := by
  have hl := zero_lt_one.trans hL
  have hs : ∀ᶠ X : ℝ in atTop, ∀ i ∈ C, ∀ φ : K →+* ℂ, ‖φ (i : K)‖ ≤ X / (2*L) := by
    refine (eventually_all_finset C).mpr fun i _ => eventually_all.mpr fun φ => ?_
    exact (eventually_ge_atTop (‖φ (i : K)‖ * (2*L))).mono fun X hX =>
      (le_div_iff₀ (by positivity)).mpr hX
  filter_upwards [hs,eventually_gt_atTop 0] with X hx hX x h i hi
  apply mem_annulus.mpr
  intro φ
  have ha := (mem_annulus.mp h) φ
  have hb := hx i hi φ
  rw [show φ ((x-i : 𝓞 K) : K) = φ (x : K) - φ (i : K) by
    simp only [RingOfIntegers.coe_eq_algebraMap,map_sub]]
  constructor
  · have hd := norm_add_le (φ (x : K) - φ (i : K)) (φ (i : K))
    rw [sub_add_cancel] at hd
    have he : X / L = 2 * (X / (2*L)) := by ring
    linarith only [hd,hb,ha.1,he]
  · refine (norm_sub_le _ _).trans ?_
    have hq := div_le_self hX.le (by linarith only [hL] : 1 ≤ 2*L)
    linarith only [ha.2,hb,hq,le_mul_of_one_le_left hX.le hL.le]

local notation "dK" => Module.finrank ℚ K

/-- Real and imaginary rotations of a single admitted word are enough
to recover the pointwise upper bound. -/
theorem sign_wave_maximal (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (h : ℕ) (n : 𝓞 K)
    (w : 𝓞 K → ℂ) (hw : w ∈ S) (hb : ∀ i, ‖w i‖ ≤ 1) :
    testCorrelation e h n w ≤ maximalTest e S h n := by
  refine le_ciSup (f := fun u : AdmissibleTests S => testCorrelation e h n u.val) ?_
    (⟨w,hw,hb⟩ : AdmissibleTests S)
  exact ⟨1,by rintro _ ⟨u,rfl⟩; exact testCorrelation_le_one e h n _ u.property.2⟩

def PullbackCost (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (T D : Finset (𝓞 K))
    (h : ℕ) (c : ℝ) (A : 𝓞 K → ℝ) : Prop :=
  ∀ p ∈ T, ∀ y ∈ D, PrimeTransfer.WaveCost (realWaves (cube e h) S) c
    (fun i => A (p*(y+i)))

theorem sign_longer_sum (e : Coordinates K) (S : Set (𝓞 K → ℂ)) {L : ℝ} (hL : 1 < L)
    {P h : ℕ} (hp : 0 < P) (hh : 0 < h) (T : Finset (𝓞 K)) [Nonempty ↥T]
    (ht : ∀ p ∈ T, Prime (Ideal.span {p}) ∧
      (Ideal.absNorm (Ideal.span {p}) : ℝ) ≤ 5/4 * (P : ℝ)^dK)
    (hs : ∀ X : ℝ, ∀ p ∈ T, ∀ x, p*x ∈ annulus K (2*L) X →
      x ∈ annulus K (4*L) (X / P)) (c : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ A : 𝓞 K → ℝ,
      (∀ n ∉ annulus K (2*L) X, A n = 0) →
      PullbackCost e S T (annulus K (2*(4*L)) (X/P)) h c A →
      |∑ n ∈ annulus K (2*L) X, markAt T n * (weight .liouville n * A n)| ≤
        (5/4*c) * maximalAverage e S (2*(4*L)) h (X/P) * X^dK := by
  have hp' : 0 < (P : ℝ) := Nat.cast_pos.mpr hp
  have hx : Tendsto (fun X : ℝ => X / P) atTop atTop := tendsto_id.atTop_div_const hp'
  have hn : (cube e h).Nonempty := Finset.card_pos.mp (by rw [card_cube]; exact pow_pos hh _)
  have hb (p : 𝓞 K) (hpT : p ∈ T) : p ≠ 0 ∧ ∀ x,
      weight .liouville (p*x) = -weight .liouville x := by
    obtain ⟨h₁,h₂⟩ := PrimeTransfer.prime_sign (ht p hpT).1
    exact ⟨h₁,fun x => by rw [liouville_mul,h₂,neg_one_mul]⟩
  filter_upwards [hx.eventually (sign_annulus_sub (cube e h)
    (show 1 < 4*L by linarith)),eventually_gt_atTop 0] with X hsub hX A hu ha
  refine (sign_dilated_bound T (annulus K (2*L) X) (annulus K (4*L) (X/P))
    (annulus K (2*(4*L)) (X/P)) (cube e h) hn S
    (fun p => (Ideal.absNorm (Ideal.span {p}) : ℝ)) (maximalTest e S h)
    (weight .liouville) A hb hu (fun p ht' x hx' =>
      hs X p ht' x (Classical.byContradiction fun hn' => hx' (hu _ hn')))
    hsub (M := 5/4 * (P : ℝ)^dK) (fun p hpT => ?_) ha
    (fun y _ => maximalTest_nonneg e S h y)
    (fun y _ => sign_wave_maximal e S h y)).trans_eq ?_
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (ht p hpT).2
  · unfold maximalAverage
    rw [div_pow]
    field_simp

/-- For a fixed cost the threshold on the short side is uniform in
the prime scale. The ambient radius can be increased after both are fixed. -/
theorem sign_longer_regular (e : Coordinates K) (S : Set (𝓞 K → ℂ)) {L c : ℝ}
    (hL : 1 < L) (hc : 0 < c)
    (hm : RegularLocal (maximalAverage e S (2*(4*L)))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ P : ℕ, 0 < P →
      ∀ T : Finset (𝓞 K), Nonempty ↥T →
      (∀ p ∈ T, Prime (Ideal.span {p}) ∧
        (Ideal.absNorm (Ideal.span {p}) : ℝ) ≤ 5/4 * (P : ℝ)^dK) →
      (∀ X : ℝ, ∀ p ∈ T, ∀ x, p*x ∈ annulus K (2*L) X →
        x ∈ annulus K (4*L) (X / P)) →
      ∀ᶠ X : ℝ in atTop, ∀ A : 𝓞 K → ℝ,
        (∀ n ∉ annulus K (2*L) X, A n = 0) →
        PullbackCost e S T (annulus K (2*(4*L)) (X/P)) h c A →
        |∑ n ∈ annulus K (2*L) X, markAt T n * (weight .liouville n * A n)| ≤
          ε * X^dK := by
  intro ε hε
  have hpos : 0 < 5/4*c := by positivity
  filter_upwards [hm (ε / (5/4*c)) (div_pos hε hpos),eventually_gt_atTop 0]
    with h hmax hh P hp T hT ht hs
  have hx : Tendsto (fun X : ℝ => X / P) atTop atTop :=
    tendsto_id.atTop_div_const (Nat.cast_pos.mpr hp)
  filter_upwards [sign_longer_sum e S hL hp hh T ht hs c,hx.eventually hmax,
    eventually_gt_atTop 0] with X hb hm' hX A hu ha
  refine (hb A hu ha).trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hX _).le)
  rw [mul_comm]
  exact ((lt_div_iff₀ hpos).mp (abs_lt.mp hm').2).le

end SarnakK.OrdinaryLaw
