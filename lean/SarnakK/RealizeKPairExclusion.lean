module

public import SarnakK.RealizeKPairPullback
public import SarnakK.KaiKBoxStage
public import SarnakK.MixedKBack

/-!
# The original horizontal exclusion rules out the two-step obstruction

The stage uses a shifted centre and an enlarged radius. The original
closed ball is contained in this enlarged ball on both sides of the
bipartition, so no further approximation is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev SimLift OrdinaryLaw Lifting MvPolynomial GraphLie MarkGraph
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {p : Presentation} {M : Realization p}
    {s D r a b u m t q₀ H : ℕ} {hM : NilSize M s D} {β : ℝ}
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

theorem shifted_ball (e : Coordinates K) (hβ : 0 ≤ β) (x : 𝓞 K) (H : ℕ) :
    Metric.closedBall (rawTime e x) (β*H) ⊆
      Metric.closedBall (rawTime e (x+centredOffset e (β*H))) (enlargement β*H:ℕ) := by
  intro y hy
  rw [Metric.mem_closedBall,dist_eq_norm] at hy ⊢
  have ho := (raw_centred e (show 0 ≤ β*H by positivity) _).mp (offset_mem e _)
  rw [map_add,← sub_sub]
  refine (norm_sub_le _ _).trans ((add_le_add hy ho).trans ?_)
  rw [← two_mul,← mul_assoc,Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold enlargement
  push_cast
  linarith [Nat.le_ceil β]

def exclusionPower (n s a b u : ℕ) :=
  max u (returnPower n s (1+(a+graphPower n b)) (graphPower n b) u)

def exclusionDegree (s : ℕ) := max s (s*(s*s)+s*(s*s))

theorem no_rows (e : Coordinates K) (T : SkewQuotient hM r (D^a))
    (hready : CompareReady K p.dim s D) (hr : r ≤ D) (hβ : 0 ≤ β)
    (ht : exclusionDegree s ≤ t) (hq : exclusionPower p.dim s a b u ≤ q₀)
    {φ : M.G ≃* M.G} {z : GraphCode (Fin p.dim) (D^graphPower p.dim b)}
    (hi : Implements hM φ (decode z))
    {ι : Type} {Z S : Finset (𝓞 K)} {idx : ↥Z → ι} {x : ι → 𝓞 K}
    {g : ι → Fin p.dim → MvPolynomial J ℝ} {side : ↥Z → Bool} {W : Stage e r}
    (hz : ∀ y : ↥Z, y.val = x (idx y) + centredOffset e (β*H))
    (h₁ : W.h = (enlargement β*H:ℕ)) (h₂ : W.d = s*(s*s))
    (hg : ∀ y : ↥Z, W.g y.val = sideVertex T idx g side φ y) (hS : S ⊆ Z)
    (hexc : ∀ j, ∀ w : HorizontalForm M t (D^q₀), ∀ d : ℕ, 0 < d → d ≤ D^q₀ →
      ¬Horizontal.Relation t (fun y => w.value (M.law.coord.symm (coords (g j) y)))
        (Metric.closedBall (rawTime e (x j)) (β*H)) d (D^q₀:ℕ))
    (hm : 0 < m) (hm' : m ≤ D^u) : ¬ ArchPeriod.RowRelation W S m ((D:ℝ)^u) := by
  rintro ⟨w,hw,hw',x₀,hx,he⟩
  let y : ↥Z := ⟨x₀,hS hx⟩
  have hD : 1 ≤ D := le_trans (by decide) hready.basic.ready.two
  obtain ⟨hleft,hright⟩ := T.linear.pair hi hD hready.basic.ready.dim
  let π := if side y then T.π else T.π ∘ φ
  have hπ : LinearQuotient hM T.law (codeDen z) (D^(1+(a+graphPower p.dim b))) π := by
    unfold π
    split <;> assumption
  have hsub : Metric.closedBall (rawTime e (x (idx y))) (β*H) ⊆
      Metric.closedBall (rawTime e x₀) W.h := by
    have hy : x₀ = x (idx y) + centredOffset e (β*H) := hz y
    rw [hy,h₁]
    exact shifted_ball e hβ _ _
  have hgy : W.g x₀ = NilPair.vertex M π (g (idx y)) := hg y
  rw [hgy,h₂] at he
  have hp := Nat.pow_le_pow_right hD ((le_max_right _ _).trans hq)
  obtain ⟨U,hU⟩ := hπ.pullback e hready (codeDen_le _ (Nat.one_le_pow _ _ hD)) hr
    ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht) hp hsub hw hw' he
  exact hexc (idx y) U m hm (hm'.trans (Nat.pow_le_pow_right hD ((le_max_left _ _).trans hq))) hU

end SarnakK.PrimeTransfer.MarkWave.NilPair
