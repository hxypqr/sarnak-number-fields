module

public import SarnakK.SignBridgeAuxiliary
public import SarnakK.SignBridgeDiagonal
public import SarnakK.SignBridgeCrossAligned
public import SarnakK.SignBridgeResidue
public import SarnakK.SignBridgeProduct

/-!
# Arithmetic estimates for a fixed list of candidate bands

All bounds hold simultaneously for every alignment and every pair
of candidates once the sampling radius is sufficiently large. The
threshold may depend on the list.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw.AuxiliaryBands
open NumberField PrimeTransfer Filter Topology
open scoped Classical BigOperators NumberField

variable {K α : Type} [Field K] [NumberField K] [Fintype α]
    {H : ℕ} {T : Finset (𝓞 K)} (U : AuxiliaryBands α H T) (e : Coordinates K)
    {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ} (reg : RegularWindows A W)

include reg in
theorem variance (hH : 0 < H) [Nonempty ↥T]
    [∀ y : ↥T, Fintype (𝓞 K ⧸ Ideal.span ({y.val} : Set (𝓞 K)))]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ i z, AlignedVariance e H (A X) z (markAt T)
      (U.site e i) ((A X).card * (U.V i)⁻¹ + ε * W X) := by
  let _ := U.single
  have := publicTop_finite (T := T) hH
  let _ := Fintype.ofFinite (𝓞 K ⧸ publicTop H T)
  refine eventually_all.mpr fun i => ?_
  have h := bandSite_both_variances e hH reg U.ideal (publicTop H T) (U.index i)
    (fun x => U.publicTop_coprime (U.index i x)) (U.coprime_band i)
    (bandWeights (U.P i)) (bandWeights_sum (U.present i) (U.prime i))
    (bandWeights_nonneg _) (U.cap i) (exposedLevel_left _ _) T
    (fun x hx => exposedLevel_right _ _ (⟨x,hx⟩ : ↥T)) he
  filter_upwards [h] with X hX z
  rw [U.site_eq]
  exact (hX z).2

def packed (B : ℝ) : Prop :=
  let _ := U.single
  BlockCounts (fun i (x : ↥(cube e H)) => Ideal.Quotient.mk (U.ideal i) (-x.val)) B B

include reg in
set_option maxHeartbeats 1000000 in
theorem cross (hH : 0 < H) {B : ℝ} (hc : U.packed e B)
    {J : Type} [Fintype J] [Nonempty J]
    {S : Set (↥(cube e H) → ℝ)} {D : J → ↥(cube e H) → ℂ}
    {η ε δ : ℝ} (hD : WordNet S D η) (hη : 0 ≤ η) (he : 0 < ε) (he' : ε ≤ 1)
    (hδ : 0 < δ)
    (hsize : ∀ i, (Fintype.card (J × J) : ℝ) ≤ Real.exp (ε^2/8 * (U.P i).card))
    (hlarge : ∀ i, 2 ≤ ε * (ε^2/8 * (U.P i).card)) :
    ∀ᶠ X in atTop, ∀ i j, i ≠ j → ∀ z,
      CrossRemoval e H (A X) (U.publicOne j) z (U.site e i) (U.site e j)
        (fun _ => productWords D) (2*η)
        ((A X).card * (2*(B+2*B+1)*(4*ε+2*η)) + δ * W X) := by
  let _ := U.single
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => (h hij).elim
  have : Nonempty ↥(U.P i) := (U.present i).to_subtype
  have := U.publicOne_finite hH j
  let _ := Fintype.ofFinite (𝓞 K ⧸ U.publicOne j)
  have h := remove_cross_aligned e hH U.ideal reg (U.publicOne j) (U.index i) (U.index j)
    (exposedLevel_left _ _) (U.publicOne_coprime hij) (exposedLevel_right _ _)
    (U.coprime_band i) (U.distinct hij) (bandWeights (U.P i)) (bandWeights (U.P j))
    (by positivity : (0 : ℝ) < 2)
    (bandWeights_uniform (U.present i) (U.prime i) (U.comparable i)) (bandWeights_nonneg _)
    (bandWeights_sum (U.present j) (U.prime j)) hc (fun _ => productWords D)
    (fun _ => hD.product_bounded) (by positivity : 0 ≤ 2*η) he he' hδ
    (by rw [Fintype.card_coe]; exact hsize i) (by rw [Fintype.card_coe]; exact hlarge i)
  filter_upwards [h] with X hX _ z
  rw [U.site_eq,U.site_eq]
  exact hX z

def product (i j : α) : 𝓞 K ⧸ U.publicAll → ↥(cube e H) → ℂ :=
  let _ := U.single
  residueProduct U.ideal (fun x => -x.val) (U.publicAll_le i) (U.publicAll_le j)
    (bandWeights (U.P i)) (bandWeights (U.P j))

omit [Fintype α] in
set_option maxHeartbeats 800000 in
theorem product_mk (i j : α) (n : 𝓞 K) (x : ↥(cube e H)) :
    U.product e i j (Ideal.Quotient.mk U.publicAll n) x =
    ((U.site e i n x * U.site e j n x : ℝ) : ℂ) := by
  let _ := U.single
  rw [U.site_eq,U.site_eq]
  exact residueProduct_mk U.ideal (fun y : ↥(cube e H) => -y.val)
    (U.publicAll_le i) (U.publicAll_le j) (bandWeights (U.P i)) (bandWeights (U.P j)) n x

omit [Fintype α] in
set_option maxHeartbeats 800000 in
theorem product_bound {G : ℝ} (hg : 0 ≤ G)
    (hb : ∀ x, (Ideal.absNorm (U.ideal x) : ℝ) ≤ G)
    (i j : α) (b : 𝓞 K ⧸ U.publicAll) (x : ↥(cube e H)) :
    ‖U.product e i j b x‖ ≤ (G+1)^2 := by
  let _ := U.single
  have hc (y : U.Label) : (Fintype.card (𝓞 K ⧸ U.ideal y) : ℝ) ≤ G := by
    rw [ideal_quotient_card]
    exact hb y
  exact residueProduct_bound U.ideal (fun y : ↥(cube e H) => -y.val)
    (U.publicAll_le i) (U.publicAll_le j) (bandWeights (U.P i)) (bandWeights (U.P j))
    (bandWeights_nonneg _) (bandWeights_sum (U.present i) (U.prime i))
    (bandWeights_nonneg _) (bandWeights_sum (U.present j) (U.prime j))
    hg (fun y => hc (U.index i y)) (fun y => hc (U.index j y)) b x

end SarnakK.OrdinaryLaw.AuxiliaryBands
