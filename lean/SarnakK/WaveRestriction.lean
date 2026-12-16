module

public import SarnakK.InverseOrders
public import SarnakK.SignBridgeWindow
public import SarnakK.PrefixBridgeRecovery

/-!
# Restricting the common family of inverse witnesses

Only one-bounded witnesses of the one-dimensional theorem are relevant.
Both uses of the family in the arithmetic argument survive the same
restriction. The orders for which the inverse theorem is supplied may
be any cofinal subset of the natural numbers.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}

def unitWaves (W : ℕ → Set (ℤ → ℂ)) (c : ℕ) : Set (ℤ → ℂ) :=
  {w | w ∈ W c ∧ ∀ i, ‖w i‖ ≤ 1}

theorem unitWaves_bounded : BoundedWaves (unitWaves W) :=
  fun _ _ h => h.2

theorem unitWaves_inverse {s : ℕ} (h : IntervalInverse W s) :
    IntervalInverse (unitWaves W) s := by
  intro η he
  obtain ⟨k,δ,hδ,hN⟩ := h η he
  refine ⟨k,δ,hδ,?_⟩
  filter_upwards [hN] with N hn g hg hu
  obtain ⟨w,hw,hb,hc⟩ := hn g hg hu
  exact ⟨w,⟨hw,hb⟩,hb,hc⟩

theorem unitWaves_pulled (e : Coordinates K) (c : ℕ) :
    pulledTests e (unitWaves W) c ⊆ pulledTests e W c := by
  intro φ hφ
  rcases hφ with h|⟨H,w,hw,he⟩
  · exact Or.inl h
  · exact Or.inr ⟨H,w,hw.1,he⟩

theorem localPieces_mono {e : Coordinates K} {S T : Set (𝓞 K → ℂ)} {H : ℕ}
    {F : 𝓞 K → ℂ} (hs : S ⊆ T) (hf : LocalPieces e S H F) : LocalPieces e T H F := by
  intro r hr z
  rcases hf r hr z with h|⟨y,c,w,hc,hw⟩
  · exact Or.inl h
  · exact Or.inr ⟨y,c,⟨w.val,hs w.property.1,w.property.2⟩,hc,hw⟩

theorem unitWaves_signs (h : FiniteWeightedSigns K W) :
    FiniteWeightedSigns K (unitWaves W) := by
  intro e hl
  obtain ⟨G,hG,hg⟩ := h e hl
  refine ⟨G,hG,?_⟩
  intro A hA c B hB ε hε
  filter_upwards [hg A hA c B hB ε hε] with P hp
  filter_upwards [hp] with X hx φ hφ
  exact hx φ (fun n => unitWaves_pulled e c (hφ n))

set_option maxHeartbeats 1200000 in
theorem unitWaves_cells {e : Coordinates K} {A : BallSupply K}
    (h : A.WaveCells e (pulledTests e W)) :
    A.WaveCells e (pulledTests e (unitWaves W)) := by
  intro m L hL H X hh hx hs D hD M R u hM hR hu
  obtain ⟨J,hJ,hj⟩ := h m L hL H X hh hx hs D hD M R u hM hR hu
  refine ⟨J,hJ,fun d => ?_⟩
  obtain ⟨k,g,hk,hg,ξ,hξ,hc⟩ := hj d
  refine ⟨k,g,hk,hg,ξ,hξ,fun c hpos => ?_⟩
  obtain ⟨C,G,hC,hG,hw⟩ := hc c hpos
  refine ⟨C,G,hC,hG,?_⟩
  intro v τ hv hτ
  filter_upwards [hw v τ hv hτ] with j h'
  intro a ha hb b i hi F hF hout hen hl
  exact h' a ha hb i hi F hF hout hen (localPieces_mono (unitWaves_pulled e m) hl)

theorem both_of_cofinal_inverse
    (hi : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse W t)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K, ∃ A : BallSupply K,
      A.WaveCells e (pulledTests e W))
    (hf : Hypothesis K → PrefixRecovery K)
    (hw : Hypothesis K → FiniteWeightedSigns K W) : Theorem12 K ∧ Theorem11 K := by
  refine both_of_waves_and_prefix (W := unitWaves W)
    (fun r hr => unitWaves_inverse (inverse_of_cofinal hi r hr)) hm hv ?_ hf
    (fun h => (unitWaves_signs (hw h)).weighted unitWaves_bounded)
  intro h e
  obtain ⟨A,hA⟩ := hl h e
  exact ⟨A,unitWaves_cells hA⟩

end SarnakK.Hecke
