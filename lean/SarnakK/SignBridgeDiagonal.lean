module

public import SarnakK.SignBridgeTranslate
public import SarnakK.SignBridgeVariance

/-!
# Simultaneous diagonal estimates on every alignment

Both the constant weight and the full top mark are allowed. No
discretization or complexity bound for the family of tests enters
these estimates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField
open scoped Classical BigOperators NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def AlignedVariance (e : Coordinates K) (H : ℕ) (A : Finset (𝓞 K)) (z : ModRing K H)
    (u : 𝓞 K → ℝ) (f : 𝓞 K → ↥(cube e H) → ℝ) (B : ℝ) : Prop :=
  (H : ℝ)^dK * (∑ n ∈ alignedClass H A z,
    𝔼 x, u (n+x.val) * (f n x)^2) ≤ B

theorem bandSite_aligned_variance (e : Coordinates K) {H : ℕ} (hH : 0 < H)
    {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ} (reg : RegularWindows A W)
    {D I : Type} [Fintype I] [DecidableEq I]
    (p : D → Ideal (𝓞 K)) [∀ j, Fintype (𝓞 K ⧸ p j)]
    (q : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ q)] (t : I → D)
    (hq : ∀ i, IsCoprime q (p (t i)))
    (hp : Pairwise (fun i j => IsCoprime (p (t i)) (p (t j))))
    (a : I → ℝ) (hs : ∑ i, a i = 1) (ha : ∀ i, 0 ≤ a i)
    {d : ℝ} (hd : ∀ i, a i * Fintype.card (𝓞 K ⧸ p (t i)) ≤ d)
    (hal : q ≤ Ideal.span ({(H : 𝓞 K)} : Set (𝓞 K)))
    (u : 𝓞 K → ℝ) (U : 𝓞 K ⧸ q → ℝ) (hu : ∀ n, U (Ideal.Quotient.mk q n) = u n)
    (hU : ∀ b, 0 ≤ U b) (hm : (𝔼 b, U b) = 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ z, AlignedVariance e H (A X) z u
      (bandSite p (fun x => -x.val) t a) ((A X).card * d + ε * W X) := by
  have : Finite (ModRing K H) := modRing_finite K hH
  refine eventually_all.mpr fun z => ?_
  have h := bandSite_variance reg p (fun x : ↥(cube e H) => -x.val) q t hq hp a hs ha hd
    (fun b x => alignmentDensity hal z b * U (b + Ideal.Quotient.mk q x.val))
    (fun b x => mul_nonneg (alignmentDensity_nonneg _ _ _) (hU _)) he
  filter_upwards [h] with X hX
  rw [aligned_mean_shift e hH hal z U,hm,one_mul] at hX
  simp only [← map_add,hu,mul_assoc,← Finset.mul_expect] at hX
  rw [alignmentDensity_sum] at hX
  exact hX

theorem bandSite_both_variances (e : Coordinates K) {H : ℕ} (hH : 0 < H)
    {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ} (reg : RegularWindows A W)
    {D I : Type} [Fintype I] [DecidableEq I]
    (p : D → Ideal (𝓞 K)) [∀ j, Fintype (𝓞 K ⧸ p j)]
    (q : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ q)] (t : I → D)
    (hq : ∀ i, IsCoprime q (p (t i)))
    (hp : Pairwise (fun i j => IsCoprime (p (t i)) (p (t j))))
    (a : I → ℝ) (hs : ∑ i, a i = 1) (ha : ∀ i, 0 ≤ a i)
    {d : ℝ} (hd : ∀ i, a i * Fintype.card (𝓞 K ⧸ p (t i)) ≤ d)
    (hal : q ≤ Ideal.span ({(H : 𝓞 K)} : Set (𝓞 K)))
    (T : Finset (𝓞 K)) [Nonempty ↥T] (ht : ∀ x ∈ T, q ≤ Ideal.span {x})
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ z,
      let f := bandSite p (fun x : ↥(cube e H) => -x.val) t a
      let B := (A X).card * d + ε * W X
      AlignedVariance e H (A X) z (fun _ => 1) f B ∧
      AlignedVariance e H (A X) z (markAt T) f B := by
  have h := bandSite_aligned_variance e hH reg p q t hq hp a hs ha hd hal
  filter_upwards [h (fun _ => 1) (fun _ => 1) (fun _ => rfl) (fun _ => zero_le_one)
    (Fintype.expect_const _) he,
    h (markAt T) (publicMark ht) (publicMark_mk ht) (publicMark_nonneg ht)
      (publicMark_mean ht) he] with X hX hY z
  exact ⟨hX z,hY z⟩

end SarnakK.OrdinaryLaw
