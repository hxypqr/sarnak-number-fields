module

public import SarnakK.RowBridgeBounds

/-!
# Site counts for the lower padded box and the upper aligned cube
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

open Hecke PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {A : RowAnalysis e} {P : BallSupply K}
    {N n q : ℕ} {M X : ℝ} (s : RowBounds A P N M)
local notation "dK" => Module.finrank ℚ K

def lowerSiteCount (e : Coordinates K) (q : ℕ) : ℕ :=
  Fintype.card ↥(centredBox e ((prefixPadding e : ℝ) * q))

theorem lowerSiteCount.bounds (e : Coordinates K) (hx : 1 ≤ X)
    (hq : X ≤ (q : ℝ)^dK) (hQ : (q : ℝ)^dK ≤ 2^dK * X) :
    X ≤ (lowerSiteCount e q : ℝ) ∧
      (lowerSiteCount e q : ℝ) ≤ (6*(prefixPadding e : ℝ))^dK * X := by
  have hq' : 1 ≤ (q : ℝ) := by
    refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (show 0 < dK from Module.finrank_pos).ne').mp ?_
    rw [one_pow]
    exact hx.trans hq
  refine ⟨?_, prefix_lower_count e
    (by exact_mod_cast show 1 ≤ prefixPadding e from prefixPadding_pos e) hq' hQ⟩
  rw [lowerSiteCount, Fintype.card_coe]
  exact hq.trans (prefix_centre_size e (prefixPadding_pos e))

include s in
set_option maxHeartbeats 800000 in
theorem RowBounds.volumes (hx : 1 ≤ X)
    (hq : X ≤ (q : ℝ)^dK) (hQ : (q : ℝ)^dK ≤ 2^dK * X)
    (hs : (N : ℝ)^dK * X ≤ (n : ℝ)^dK)
    (hs' : (n : ℝ)^dK ≤ 2^dK * ((N : ℝ)^dK * X)) :
    (N : ℝ) ≤ n ∧
    2 * (N : ℝ)^dK * lowerSiteCount e q ≤ M * (n : ℝ)^dK ∧
    (n : ℝ)^dK ≤ M * ((N : ℝ)^dK / 2) * lowerSiteCount e q := by
  obtain ⟨hl,hu⟩ := lowerSiteCount.bounds e hx hq hQ
  have hm : 0 ≤ M := (by norm_num : (0:ℝ) ≤ 8).trans s.slow
  refine ⟨(pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 0 < dK from Module.finrank_pos).ne').mp
    ((le_mul_of_one_le_right (by positivity) hx).trans hs),?_,?_⟩
  · calc
      _ ≤ 2 * (N : ℝ)^dK * ((6*(prefixPadding e : ℝ))^dK * X) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = 2 * (6*(prefixPadding e : ℝ))^dK * ((N : ℝ)^dK * X) := by ring
      _ ≤ _ := mul_le_mul s.padding hs (by positivity) hm
  · calc
      _ ≤ _ := hs'
      _ = 2 * (2:ℝ)^dK * ((N : ℝ)^dK / 2) * X := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right s.doubling (by positivity))
        hl (by positivity) (by positivity)

variable {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} (L : UpperBox e Ω R U P)
    {W : EntropyState e R U} {ζ : ℝ} (D : EntropySlice W ζ)

theorem EntropySlice.upper_sites (hR : Tendsto R (U : Filter ℕ) atTop)
    {k : ℕ} (hk : 0 < k) (hn : 0 < n)
    (he : D.inner = L.prefixWindow hR hk
      (s := cube e n) (by rw [← Finset.card_pos,card_cube]; positivity)) :
    (Fintype.card D.state.V : ℝ) = (n : ℝ)^dK ∧
    ∀ x y j, |(e (D.state.site x - D.state.site y) j : ℝ)| ≤ n := by
  change (Fintype.card D.inner.V : ℝ) = (n : ℝ)^dK ∧
    ∀ x y j, |(e (D.inner.site x - D.inner.site y) j : ℝ)| ≤ n
  rw [he]
  constructor
  · change (Fintype.card ↥(cube e n) : ℝ) = _
    rw [Fintype.card_coe,card_cube,Nat.cast_pow]
  · intro x y j
    change |(e (x.val - y.val) j : ℝ)| ≤ n
    simpa only [neg_sub_neg] using neg_cube_diameter e y x j

theorem EntropySlice.lower_sites (hR : Tendsto R (U : Filter ℕ) atTop)
    {k : ℕ} (hk : 0 < k)
    (he : D.inner = L.prefixWindow hR hk
      (prefix_centre_nonempty e ((prefixPadding e : ℝ)*q))) :
    Fintype.card D.state.V = lowerSiteCount e q := by
  change Fintype.card D.inner.V = _
  rw [he]
  rfl

end SarnakK.OrdinaryLaw
