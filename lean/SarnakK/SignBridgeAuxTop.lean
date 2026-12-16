module

public import SarnakK.SignBridgeAuxTests
public import SarnakK.SignBridgeAlignedRemoval

/-!
# Removing the common top mark for all candidate pairs

The whole list of auxiliary residues may be exposed first. The
threshold for the sampling radius is then uniform over both chosen
bands. Their number incurs no loss in the concentration estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Filter Topology Hecke
open scoped Classical BigOperators NumberField

variable {K α : Type} [Field K] [NumberField K] [Fintype α]
    {H : ℕ} {T : Finset (𝓞 K)}
local notation "dK" => Module.finrank ℚ K

structure TopCap (e : Coordinates K) (H : ℕ) (T : Finset (𝓞 K)) (L c : ℝ) : Prop where
  side : ∀ y ∈ T, IsCoprime (Ideal.span {(H : 𝓞 K)}) (Ideal.span {y})
  distinct : Pairwise (fun x y : ↥T => IsCoprime (Ideal.span {x.val}) (Ideal.span {y.val}))
  nonzero : ∀ p ∈ T, Ideal.span ({p} : Set (𝓞 K)) ≠ ⊥
  pos : 0 < L
  packing : 0 < c
  cap : ∀ p ∈ T, (Ideal.absNorm (Ideal.span {p}) : ℝ) ≤ L * (H : ℝ)^dK
  count : ∀ p ∈ T, ∀ z : 𝓞 K ⧸ Ideal.span ({p} : Set (𝓞 K)),
      ((Finset.univ.filter (fun x : ↥(cube e H) =>
        z = Ideal.Quotient.mk _ (-x.val))).card : ℝ) ≤
      1 + c * (H : ℝ)^dK / (Ideal.absNorm (Ideal.span {p}) : ℝ)

namespace AuxiliaryBands

variable (U : AuxiliaryBands α H T) (e : Coordinates K)
    {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ} (reg : RegularWindows A W)

include reg in
set_option maxHeartbeats 1500000 in
theorem remove (hH : 0 < H) [Nonempty ↥T]
    [∀ y : ↥T, Fintype (𝓞 K ⧸ Ideal.span ({y.val} : Set (𝓞 K)))]
    {L c G : ℝ} (ht : TopCap e H T L c) (hg : 0 ≤ G)
    (hb : ∀ x, (Ideal.absNorm (U.ideal x) : ℝ) ≤ G)
    {J : Type} [Fintype J] [Nonempty J]
    {S : Set (↥(cube e H) → ℝ)} {D : J → ↥(cube e H) → ℂ}
    {η ε δ : ℝ} (hD : WordNet S D η) (hη : 0 ≤ η) (he : 0 < ε) (he' : ε ≤ 1)
    (hδ : 0 < δ)
    (hsize : (Fintype.card (J × J) : ℝ) ≤ Real.exp (ε^2/8 * T.card))
    (hlarge : 2 ≤ ε * (ε^2/8 * T.card))
    (hsmall : (L+c+1)*(G+1)^2*(4*ε+2*η) ≤ δ) :
    ∀ᶠ X in atTop, ∀ i j z, AlignedRemoval e H T (A X) U.publicAll z
      (U.product e i j) (fun _ => productWords D) (2*η) (W X) δ := by
  have : Finite (ModRing K H) := modRing_finite K hH
  have := U.publicAll_finite hH
  let _ := Fintype.ofFinite (𝓞 K ⧸ U.publicAll)
  have ha : U.publicAll ≤ Ideal.span ({(H : 𝓞 K)} : Set (𝓞 K)) := exposedLevel_left _ _
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun z => ?_
  have h := delete_marked_tests reg e hH T U.publicAll
    (fun y hy => U.publicAll_coprime hy (ht.side y hy)) ht.distinct ht.nonzero
    ht.pos ht.packing ht.cap ht.count
    (alignmentDensity ha z) (alignmentDensity_nonneg ha z) (alignmentDensity_mean ha z)
    (U.product e i j) (fun _ => productWords D) (U.product_bound e hg hb i j)
    (fun _ => hD.product_bounded) (by positivity) (by positivity : 0 ≤ 2*η) he he' hδ hsize hlarge
  filter_upwards [h] with X hX φ hφ
  have hm := hX φ (fun n hn hn' => hφ n
    (Finset.mem_filter.mpr ⟨hn,alignmentDensity_mem ha z n hn'⟩))
  rw [alignmentDensity_sum] at hm
  rw [mul_add δ,mul_comm δ ((A X).card : ℝ)]
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)) le_rfl)

end AuxiliaryBands
end SarnakK.OrdinaryLaw
