module

public import SarnakK.SignBridgeAtoms
public import SarnakK.SignBridgeVolume
public import SarnakK.SignBridgeCarrier

/-!
# Shared mark estimates over all positive word sizes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {Ω P T F V : Finset (𝓞 K)}
    {D E : Set (𝓞 K → ℂ)} {a b c ε : ℝ} {U : Fin 4 → Set (Space Ω)}

theorem GramAtoms.restrict (h : GramAtoms Ω T P D a c U) (hs : E ⊆ D)
    (hb : b ≤ a) : GramAtoms Ω T P E b c U := by
  obtain ⟨t,R,hR,hr,h⟩ := h
  exact ⟨t,R,hR,(mul_le_mul_of_nonneg_left hb hR).trans hr,fun X hx => h X (hs hx)⟩

theorem RemovalAtoms.mono (h : RemovalAtoms Ω T D a ε) (hs : E ⊆ D)
    (hb : 0 ≤ b) (hle : b ≤ a) : RemovalAtoms Ω T E b ε := by
  obtain ⟨r,hr,he,h⟩ := h
  exact ⟨r,hr,(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hle _) hr).trans he,
    fun X hx Y hy => h X (hs hx) Y (hs hy)⟩

omit [NumberField K] in
theorem Supported.restrict (h : Supported D F) (hs : E ⊆ D)
    (hv : F ⊆ V) : Supported E V :=
  fun X hx n hn => h X (hs hx) n (mt (@hv n) hn)

theorem atom_volume (e : Coordinates K) (Q : BallSupply K) {L : ℝ} (hL : 1 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ P : ℕ in atTop, ∀ᶠ Y : ℝ in atTop,
      ∀ h : ℕ, 0 < h → volume (Q.T P) (annulus K (4*L) (h*Y)) ≤ M := by
  obtain ⟨M,hM,hm⟩ := volume_annulus e Q (show 1 < 4*L by linarith)
  refine ⟨M,hM,?_⟩
  filter_upwards [hm] with P hp
  obtain ⟨R,hR⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop R,eventually_gt_atTop 0] with Y hr hy h hh
  exact hR _ (hr.trans (le_mul_of_one_le_left hy.le (Nat.one_le_cast.mpr hh)))

end SarnakK.WeightedDescent.Harmonic
