module

public import SarnakK.SignBridgeCross
public import SarnakK.SignBridgeDensity
public import SarnakK.RaisingBridgeIdeals
public import SarnakK.Transversal

/-!
# Two distinct auxiliary prime bands on a short cube

One uniform packing constant handles all pairs with product of norms
at most the cube volume. The alignment is exposed together with the
second band. The threshold in the sampling radius works for every
alignment, with no dependence in the error on the number of classes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology PrimeTransfer NumberField
open scoped Classical BigOperators NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem cube_block_counts (e : Coordinates K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ H : ℕ in atTop, ∀ {D : Type}
      (p : D → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ p i)],
      (∀ i, p i ≠ ⊥) → Pairwise (fun i j => IsCoprime (p i) (p j)) →
      (∀ i, (Ideal.absNorm (p i) : ℝ) ≤ (H : ℝ)^dK) →
      (∀ i j, i ≠ j → (Ideal.absNorm (p i) : ℝ) * Ideal.absNorm (p j) ≤ (H : ℝ)^dK) →
      BlockCounts (fun i (x : ↥(cube e H)) => Ideal.Quotient.mk (p i) (-x.val)) B B := by
  obtain ⟨c,hc,h⟩ := eventual_ideal_block_counts e
  refine ⟨1+c,by positivity,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with H hH
  intro D p _ hn hp hs ht
  have hcard : (H : ℝ)^dK = Fintype.card ↥(cube e H) := by
    rw [Fintype.card_coe,card_cube,Nat.cast_pow]
  refine hH _ (neg_cube_injective e H) (neg_cube_diameter e) hcard.le p hn hp
    zero_le_one zero_le_one ?_ ?_
  · intro i
    rw [one_mul,← hcard]
    exact hs i
  intro i j hne
  rw [one_mul,← hcard]
  exact ht i j hne

def CrossRemoval (e : Coordinates K) (H : ℕ) (A : Finset (𝓞 K)) (q : Ideal (𝓞 K))
    (z : ModRing K H) {J : Type} (f g : 𝓞 K → ↥(cube e H) → ℝ)
    (L : 𝓞 K ⧸ q → J → ↥(cube e H) → ℂ) (η E : ℝ) : Prop :=
  ∀ φ : 𝓞 K → ↥(cube e H) → ℂ,
    (∀ n ∈ alignedClass H A z, ∃ j, ∀ x, ‖φ n x - L (Ideal.Quotient.mk q n) j x‖ ≤ η) →
    (H : ℝ)^dK * (∑ n ∈ alignedClass H A z,
      ‖𝔼 x, ((f n x * g n x : ℝ) : ℂ) * φ n x‖) ≤ E

theorem remove_cross_aligned (e : Coordinates K) {H : ℕ} (hH : 0 < H)
    {I Y D J : Type} [Fintype Y] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (p : D → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ p i)]
    {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ} (reg : RegularWindows A W)
    (q : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ q)] (t : I → D) (d : Y → D)
    (ha : q ≤ Ideal.span ({(H : 𝓞 K)} : Set (𝓞 K)))
    (hq : ∀ i, IsCoprime q (p (t i))) (hr : ∀ j, q ≤ p (d j))
    (hp : Pairwise (fun i j => IsCoprime (p (t i)) (p (t j))))
    (ht : ∀ i j, t i ≠ d j)
    (u : I → ℝ) (w : Y → ℝ) {κ B : ℝ} (hκ : 0 < κ)
    (hu : ∀ i, |(Fintype.card I : ℝ) * u i| ≤ κ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hc : BlockCounts (fun i (x : ↥(cube e H)) => Ideal.Quotient.mk (p i) (-x.val)) B B)
    (L : 𝓞 K ⧸ q → J → ↥(cube e H) → ℂ) (hL : ∀ b j x, ‖L b j x‖ ≤ 1)
    {η ε δ : ℝ} (hη : 0 ≤ η) (he : 0 < ε) (he' : ε ≤ 1) (hδ : 0 < δ)
    (hsize : (Fintype.card J : ℝ) ≤ Real.exp (ε^2/8 * Fintype.card I))
    (hlarge : 2 ≤ ε * (ε^2/8 * Fintype.card I)) :
    ∀ᶠ X in atTop, ∀ z, CrossRemoval e H (A X) q z
      (bandSite p (fun x => -x.val) t u) (bandSite p (fun x => -x.val) d w)
      L η ((A X).card * (κ*(B+2*B+1)*(4*ε+η)) + δ * W X) := by
  have : Finite (ModRing K H) := modRing_finite K hH
  have : Nonempty ↥(cube e H) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,card_cube]
    positivity)
  refine eventually_all.mpr fun z => ?_
  have h := remove_cross p (fun x : ↥(cube e H) => -x.val) reg q t d hq hr hp ht u w
    hκ hu hw hs hc (alignmentDensity ha z) (alignmentDensity_nonneg ha z)
    (alignmentDensity_mean ha z) L hL hη he he' hδ hsize hlarge
  filter_upwards [h] with X hX φ hφ
  have hb := hX φ (fun n hn hn' => hφ n
    (Finset.mem_filter.mpr ⟨hn,alignmentDensity_mem ha z n hn'⟩))
  rw [alignmentDensity_sum] at hb
  exact hb

end SarnakK.OrdinaryLaw
