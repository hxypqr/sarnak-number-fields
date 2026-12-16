module

public import SarnakK.RaisingBridgeCutPull

/-!
# The single-cube input for a change of length

At the first level the prime radius may range from the seventh to
the nineteenth root of the lower side, up to the dyadic conversion.
The approximation requested here has the same number of cuts before
and after taking the directional average.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

def ShortCutApproximation (e : Coordinates K) (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ (H : BallSupply K) (k : ℕ), 2*dK ≤ k → ∀ t : ℝ, 0 < t →
  ∀ᶠ i : ℕ in atTop, ∀ h : ℕ, (∃ m : ℕ, h = 2^m) →
    (i+1)^7 ≤ h → h ≤ (i+1)^19 →
    CutApproximation e S k k (H.T (2^i)) (2^i*h) t

structure ShortScale (K : Type) [Field K] [NumberField K] (i h : ℕ) (Y : ℝ) : Prop where
  dyadic : ∃ m : ℕ, h = 2^m
  lower : (i+1)^7 ≤ h
  upper : h ≤ (i+1)^19
  small : h ≤ 2^i
  large : gridRadius K i ≤ Y

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

theorem ShortScale.log {i h : ℕ} {Y : ℝ} (s : ShortScale K i h Y) :
    Real.log h ≤ 1*((i:ℝ)+1) := by
  have hh : 0 < h := lt_of_lt_of_le (by positivity) s.lower
  have h₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have ht := Real.log_le_log (Nat.cast_pos.mpr hh : (0:ℝ)<h) (Nat.cast_le.mpr s.small)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at ht
  rw [one_mul]
  exact ht.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans
    (le_add_of_nonneg_right zero_le_one))

def ShortReturn (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (H : BallSupply K)
    (k i h : ℕ) (L a Y A c G ε : ℝ) : Prop :=
  let B := cutMesh e S k L Y h
  let E := cutMesh e S (k+2*dK) (a^3*L) Y (2^i*h)
  (∀ X : 𝓞 K → ℂ, WaveCost B A X →
    ∃ X', WaveCost E (c*A) X' ∧ Nonempty (RoundedLift (H.T (2^i)) X X' ε G)) ∧
  (∀ n h' : ℕ, 0 < n → 0 < h' → 2^i*h = n*h' →
    ∀ p ∈ H.T n, ∀ X ∈ E, WaveCost (cutMesh e S (k+2*dK+2*dK) (a^3*(a^3*L)) Y h')
      c (primePull p X))

set_option maxHeartbeats 900000 in
theorem CutModel.short_return (model : CutModel e S) (apx : ShortCutApproximation e S)
    (H : BallSupply K) {L a : ℝ} (hL : 1 < L) (ha : 1 < a) (ha₂ : a ≤ 2)
    (hn : ∀ n, H.T n ⊆ annulus K a n) :
    ∃ c₀ R : ℝ, 1 ≤ c₀ ∧ 0 < R ∧ ∀ (k : ℕ) {A c G ε : ℝ},
      0 < A → c₀ ≤ c → c*A*R ≤ G → 0 < ε →
      ∀ᶠ i : ℕ in atTop, ∀ {h : ℕ} {Y : ℝ}, ShortScale K i h Y →
        ShortReturn e S H k i h L a Y A c G ε := by
  obtain ⟨c₁,R,hc₁,hR,hr⟩ := model.raise H hL ha ha₂ hn
  obtain ⟨c₂,_,hp⟩ := model.pull (width_step hL ha) ha ha₂
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1 hp
  refine ⟨max c₁ c₂,R,hc₁.trans (le_max_left _ _),hR,?_⟩
  intro k A c G ε hA hc hG he
  obtain ⟨t,ht,hs⟩ := hr k (k+2*dK) hA
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hc) hA.le) hG he zero_le_one
  filter_upwards [hs,apx H (k+2*dK) (by omega) t ht,
    (gridRadius_tendsto K).eventually (eventually_ge_atTop Y₀)] with i hstep ha' hy
  intro h Y s
  refine ⟨hstep s.dyadic (by exact_mod_cast s.lower) s.log s.large
    (ha' h s.dyadic s.lower s.upper),?_⟩
  intro n h' hn' hh heq p hmem
  exact hY₀ Y (hy.trans s.large) hh hn' heq le_rfl le_rfl ((le_max_right _ _).trans hc)
    p (hn _ hmem)

end SarnakK.PrimeTransfer
