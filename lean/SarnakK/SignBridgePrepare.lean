module

public import SarnakK.SignBridgePrepared

/-!
# Preparing all finite sign levels

A common cost multiplier is chosen before the tolerance. Each
level uses the actual clipped dictionary and both factorizations
of the same larger mesh.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {L a : ℝ}

set_option maxHeartbeats 1800000 in
theorem prepare_step (model : CutModel e S) (apx : BandApproximation e S)
    (U : BallSupply K) (hL : 1 < L) (ha : 1 < a) (ha₂ : a ≤ 2)
    (hn : ∀ n, U.T n ⊆ annulus K a n) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ (k : ℕ) {A c ε : ℝ}, 0 < A → c₀ ≤ c → 0 < ε →
      ∀ᶠ i : ℕ in atTop, ∀ h g : ℕ, PairScale i h g →
        ∀ᶠ Y : ℝ in atTop, Nonempty (Prepared e S U k i h g L a Y A c ε) := by
  obtain ⟨c₁,R₀,hc₁,hR₀,hs⟩ := cut_samples model U hL ha ha₂ hn
  obtain ⟨c₂,_,hp⟩ := model.pull hL ha ha₂
  obtain ⟨c₃,_,hp'⟩ := model.pull (width_step hL ha) ha ha₂
  obtain ⟨C,hC,hgrid⟩ := annulus_grid e hL
  obtain ⟨D,hD,hgrid'⟩ := annulus_grid e (width_step hL ha)
  let R := max R₀ (Real.sqrt (2*C+2*D))
  have hR := hR₀.trans_le (le_max_left R₀ (Real.sqrt (2*C+2*D)))
  have hsum : 2*C+2*D ≤ R^2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 2*C+2*D)]
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
  refine ⟨max c₁ (max c₂ c₃),hc₁.trans (le_max_left _ _),?_⟩
  intro k A c ε hA hc he
  obtain ⟨hc',hc'',hc'''⟩ := (max_le_iff.mp hc).imp_right max_le_iff.mp
  have hcp := zero_lt_one.trans_le (hc₁.trans hc')
  obtain ⟨η,hη,hη',hbudget,hdiag⟩ := paired_precision U he (show 0 ≤ c*A*R by positivity)
  obtain ⟨t,ht,hraise⟩ := hs (R := R) (le_max_left _ _) k (k+2*dK)
    hA (mul_le_mul_of_nonneg_right hc' hA.le) hη (by norm_num : (0:ℝ) ≤ 4)
  filter_upwards [hraise,hdiag,apx U (k+2*dK) (by omega) t ht] with i hi hd ha'
  intro h g scale
  obtain ⟨j,hij,hj,hj',hlog⟩ := scale.words
  have hh : 0 < h := by rw [scale.side]; exact Nat.mul_pos (by positivity) scale.small
  filter_upwards [hp,hp',hgrid 1 zero_lt_one,hgrid' 1 zero_lt_one,
    eventually_ge_atTop (gridRadius K i)] with Y hl hu hg hg' hY
  have hlow : (1+1)*gridScale K L Y ≤ R^2 := by
    linarith only [(hg h hh).scale_upper,hD,hsum]
  have hhigh : (1+1)*gridScale K (a^3*L) Y ≤ R^2 := by
    linarith only [(hg' g scale.small).scale_upper,hC,hsum]
  obtain ⟨lo⟩ := mesh_window (hg h hh) hlow (cutWords_unit model.unit (k := k))
  obtain ⟨up⟩ := mesh_window (hg' (2^i*h) (by positivity)) hhigh
    (cutWords_unit model.unit (k := k+2*dK))
  obtain ⟨sm⟩ := mesh_window (hg' g scale.small) hhigh (cutWords_unit model.unit (k := k+2*dK))
  refine ⟨⟨R,η,hR.le,hη.le,hη',hbudget,hd,lo,up,sm,?_,?_,?_⟩⟩
  · intro p hp
    exact hl scale.small (by positivity) scale.side le_rfl le_rfl hc'' p (hn _ hp)
  · intro n h' hn' hh' heq p hp
    exact hu hh' hn' heq le_rfl le_rfl hc''' p (hn _ hp)
  exact hi j hij hj scale.power hj' hlog hY
    (ha' h scale.power scale.lower scale.cap) up

end SarnakK.WeightedDescent.Harmonic
