module

public import SarnakK.SignBridgeRemoval
public import SarnakK.SignBridgeDensity

/-!
# Uniform deletion on every alignment

The final threshold in the sampling radius works simultaneously for
all residue classes at the fixed short side. The index of a class is
paid by the public density and never enters the row cap.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Filter Topology NumberField OrdinaryLaw
open scoped Classical BigOperators NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def AlignedRemoval (e : Coordinates K) (H : ℕ) (T A : Finset (𝓞 K))
    (q : Ideal (𝓞 K)) (z : ModRing K H) {J : Type}
    (g : 𝓞 K ⧸ q → ↥(cube e H) → ℂ)
    (D : 𝓞 K ⧸ q → J → ↥(cube e H) → ℂ)
    (η W δ : ℝ) : Prop :=
  ∀ φ : 𝓞 K → ↥(cube e H) → ℂ,
    (∀ n ∈ alignedClass H A z, ∃ j, ∀ x, ‖φ n x - D (Ideal.Quotient.mk q n) j x‖ ≤ η) →
    (H : ℝ)^dK * (∑ n ∈ alignedClass H A z, ‖𝔼 x : ↥(cube e H),
      ((markAt T (n+x.val) - 1 : ℝ) : ℂ) * (g (Ideal.Quotient.mk q n) x * φ n x)‖) ≤
      δ * (A.card + W)

theorem BallSupply.erase_aligned (Q : BallSupply K) (e : Coordinates K)
    {P H : ℕ → ℕ} (hP : Tendsto P atTop atTop) (hH : Tendsto H atTop atTop)
    {A : ℕ → ℝ → Finset (𝓞 K)} {W : ℕ → ℝ → ℝ}
    (reg : ∀ n, RegularWindows (A n) (W n))
    (q : ℕ → Ideal (𝓞 K)) [∀ n, Fintype (𝓞 K ⧸ q n)]
    (hq : ∀ᶠ n in atTop, ∀ p ∈ Q.T (P n), IsCoprime (q n) (Ideal.span {p}))
    {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    (ha : ∀ n, q n ≤ Ideal.span ({(H n : 𝓞 K)} : Set (𝓞 K)))
    (g : ∀ n, 𝓞 K ⧸ q n → ↥(cube e (H n)) → ℂ)
    (D : ∀ n, 𝓞 K ⧸ q n → J n → ↥(cube e (H n)) → ℂ)
    {G η : ℕ → ℝ} (hg : ∀ᶠ n in atTop, ∀ b x, ‖g n b x‖ ≤ G n)
    (hd : ∀ᶠ n in atTop, ∀ b j x, ‖D n b j x‖ ≤ 1)
    (hG : ∀ᶠ n in atTop, 0 < G n) (hη : ∀ᶠ n in atTop, 0 ≤ η n)
    (hr : RemovalRate (fun n => (Q.T (P n)).card) (fun n => Fintype.card (J n))
      (fun n => removalScale dK (P n) (H n) (G n)) η) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ᶠ X in atTop, ∀ z,
      AlignedRemoval e (H n) (Q.T (P n)) (A n X) (q n) z
        (g n) (D n) (η n) (W n X) δ := by
  intro δ hδ
  let Good (n : ℕ) (z : ModRing K (H n)) := ∀ᶠ X in atTop,
    AlignedRemoval e (H n) (Q.T (P n)) (A n X) (q n) z
      (g n) (D n) (η n) (W n X) δ
  have hs : ∀ᶠ n in atTop, ∀ z, Good n z := by
    apply eventually_all_choices
    intro z
    have hb := Q.erase_public e hP hH reg q hq
      (fun n => alignmentDensity (ha n) (z n))
      (fun n => alignmentDensity_nonneg (ha n) (z n))
      (fun n => alignmentDensity_mean (ha n) (z n))
      g D hg hd hG hη hr δ hδ
    filter_upwards [hb] with n hn
    unfold Good
    filter_upwards [hn] with X hX φ hφ
    have ht := hX φ (fun m hm hm' => hφ m
      (Finset.mem_filter.mpr ⟨hm,alignmentDensity_mem (ha n) (z n) m hm'⟩))
    rw [alignmentDensity_sum] at ht
    exact ht
  filter_upwards [hs,hH.eventually (eventually_gt_atTop 0)] with n hn hp
  have : Finite (ModRing K (H n)) := modRing_finite K hp
  exact eventually_all.mpr hn

end SarnakK.Hecke
