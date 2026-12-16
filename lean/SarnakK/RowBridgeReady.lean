module

public import SarnakK.RowBridgeGrowth
public import SarnakK.RowBridgeAtRates

/-!
# Realizing all row checks in the two prescribed geometric windows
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
    {N n q : ℕ} {M X H : ℝ} (s : RowBounds A P N M)
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {B D : EntropyState e R U} {ξ ζ : ℝ} (lo : EntropySlice B ξ) (up : EntropySlice D ζ)
local notation "dK" => Module.finrank ℚ K

/-- The same H and M are used for every prefix at a given stage.
The final alphabet allowance may depend on the chosen top radius. -/
structure CheckedRows (A : RowAnalysis e) (S : EntropySlots K) (b : S.Tuple)
    (B D : EntropyState e R U) (T : Finset (𝓞 K)) (N H : ℕ) (M : ℝ) where
  checks : RowChecks A S b B D T M⁻¹
  height : checks.H = H
  low : checks.Y = (N : ℝ)^dK / 2
  high : checks.Z ≤ 2 * (N : ℝ)^dK
  alphabet : max 1 D.budget ≤ finalWordBound M H ((N : ℝ)^dK)
  radius : Real.log N / H ≤ M⁻¹
  expense : ((H : ℝ)^5 * finalWordBound M H ((N : ℝ)^dK)) * Real.log N / (N : ℝ)^dK ≤ M⁻¹

variable {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} (L : UpperBox e Ω R U P)
    {k₁ k₂ h : ℕ} {T : Finset (𝓞 K)} (S : EntropySlots K) (b : S.Tuple)

include s in
set_option maxHeartbeats 4000000 in
theorem RowBounds.check
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hn : 0 < n)
    (hx : 1 ≤ X) (hq : X ≤ (q : ℝ)^dK) (hQ : (q : ℝ)^dK ≤ 2^dK * X)
    (hs : (N : ℝ)^dK * X ≤ (n : ℝ)^dK)
    (hs' : (n : ℝ)^dK ≤ 2^dK * ((N : ℝ)^dK * X))
    (hlo : lo.inner = L.prefixWindow hR hk₁
      (prefix_centre_nonempty e ((prefixPadding e : ℝ)*q)))
    (hup : up.inner = L.prefixWindow hR hk₂
      (s := cube e n) (by rw [← Finset.card_pos,card_cube]; positivity))
    (hH : lowerSiteCount e q ≤ h) (hsep : (h : ℝ)^3 ≤ (N : ℝ)^dK / 2)
    {a w g f : ℝ} (hl : B.Rate a g) (hu : D.Rate w f) (hζ : 0 ≤ ζ)
    (hlow : ξ * M^6 ≤ Real.exp g) (hhigh : ζ * M^3 * (h : ℝ)^6 ≤ Real.exp f)
    (hT : T = P.T N)
    (hcount : 5 ≤ Fintype.card S.S)
    (hprime : ∀ i, (chosenIdeals S.ideals b i).IsPrime)
    (hcut : ∀ i, h^3 < Ideal.absNorm (chosenIdeals S.ideals b i))
    (hspan : ∀ d, (Ideal.absNorm (rowModulus (chosenIdeals S.ideals b) d) : ℝ) ∈
      Set.Icc ((N : ℝ)^dK / 2) (2 * (N : ℝ)^dK))
    (hratio : (∏ i, S.rowRatio b i) ≤ M) :
    Nonempty (CheckedRows A S b lo.state up.state T N h M) := by
  subst T
  obtain ⟨hv,hd⟩ := up.upper_sites L hR hk₂ hn hup
  obtain ⟨r,hw⟩ := s.regime lo up hR hx hq hQ hs hs' (lo.lower_sites L hR hk₁ hlo)
    hv (Nat.cast_le.mpr hH) hsep hl hu hζ hlow hhigh
  have hcost := s.final_cost r
  have hp : 0 ≤ (N : ℝ)^dK := by positivity
  have ht (i : ↥(P.T N)) := P.bounds N i.val i.property
  let model : RowGrowth A S b lo.state up.state (P.T N) M := {
    X := n
    Y := (N : ℝ)^dK / 2
    Z := 2 * (N : ℝ)^dK
    N := 3/4 * (N : ℝ)^dK
    H := h
    regime := r
    count := hcount
    slots := hprime
    band := fun i => Ideal.isPrime_of_prime (ht i).1
    injective := fun i j e => Subtype.ext (P.inj N i.property j.property e)
    lower := fun i => (ht i).2.1
    upper := fun i => (ht i).2.2.trans (by linarith only [hp])
    cutoff := hcut
    left := by linarith only [hp]
    right := by linarith only [hp]
    low := fun d => (hspan d).1
    high := fun d => (hspan d).2
    start := s.start.trans (s.volumes hx hq hQ hs hs').1
    nonneg := Nat.cast_nonneg _
    diameter := hd
    volume := hv.symm.trans_le (le_mul_of_one_le_left (by positivity) r.one)
    ratio := hratio
    constants := s.constants
    packing := s.packing
    degree := s.degree }
  exact ⟨⟨model.checks,rfl,rfl,le_rfl,hw,hcost.1,hcost.2⟩⟩

end SarnakK.OrdinaryLaw
