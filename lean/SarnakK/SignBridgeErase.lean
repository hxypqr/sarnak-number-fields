module

public import SarnakK.SignBridgeRows

/-!
# Removing the large marks under a public weight

A public residue includes any alignment information and may encode
auxiliary marks. Coprimality separates it from the large prime labels.
The test word can depend on the entire start and the ambient radius.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField
open scoped Classical BigOperators NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem delete_marked_tests {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ}
    (reg : RegularWindows A W) (e : Coordinates K) {H : ℕ} (hH : 0 < H)
    (T : Finset (𝓞 K)) [Nonempty ↥T]
    [∀ p : ↥T, Fintype (𝓞 K ⧸ Ideal.span ({p.val} : Set (𝓞 K)))]
    (q : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ q)]
    (hq : ∀ p ∈ T, IsCoprime q (Ideal.span {p}))
    (hp : Pairwise (fun i j : ↥T => IsCoprime (Ideal.span {i.val}) (Ideal.span {j.val})))
    (hne : ∀ p ∈ T, Ideal.span ({p} : Set (𝓞 K)) ≠ ⊥)
    {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hcap : ∀ p ∈ T, (Ideal.absNorm (Ideal.span {p}) : ℝ) ≤ L * (H : ℝ)^dK)
    (hcount : ∀ p ∈ T, ∀ z : 𝓞 K ⧸ Ideal.span ({p} : Set (𝓞 K)),
      ((Finset.univ.filter (fun x : ↥(cube e H) =>
        z = Ideal.Quotient.mk _ (-x.val))).card : ℝ) ≤
      1 + c * (H : ℝ)^dK / (Ideal.absNorm (Ideal.span {p}) : ℝ))
    {J : Type} [Fintype J] [Nonempty J]
    (ρ : 𝓞 K ⧸ q → ℝ) (hρ : ∀ b, 0 ≤ ρ b) (hmean : (𝔼 b, ρ b) = 1)
    (g : 𝓞 K ⧸ q → ↥(cube e H) → ℂ)
    (D : 𝓞 K ⧸ q → J → ↥(cube e H) → ℂ)
    {G η ε δ : ℝ} (hg : ∀ b x, ‖g b x‖ ≤ G) (hd : ∀ b j x, ‖D b j x‖ ≤ 1)
    (hG : 0 < G) (hη : 0 ≤ η) (he : 0 < ε) (he' : ε ≤ 1) (hδ : 0 < δ)
    (hsize : (Fintype.card J : ℝ) ≤ Real.exp (ε^2/8 * T.card))
    (hlarge : 2 ≤ ε * (ε^2/8 * T.card)) :
    ∀ᶠ X in atTop, ∀ φ : 𝓞 K → ↥(cube e H) → ℂ,
      (∀ n ∈ A X, 0 < ρ (Ideal.Quotient.mk q n) → ∃ j, ∀ x, ‖φ n x - D (Ideal.Quotient.mk q n) j x‖ ≤ η) →
      (∑ n ∈ A X, ρ (Ideal.Quotient.mk q n) * ‖𝔼 x : ↥(cube e H), ((markAt T (n+x.val) - 1 : ℝ) : ℂ) *
        (g (Ideal.Quotient.mk q n) x * φ n x)‖) ≤
        (A X).card * ((L+c+1)*G*(4*ε+η)) + δ * W X := by
  let p (i : ↥T) := Ideal.span ({i.val} : Set (𝓞 K))
  let d (b : 𝓞 K ⧸ q) (j : J) (_ : ↥T) (x : ↥(cube e H)) := g b x * D b j x
  have hb (b : 𝓞 K ⧸ q) (j : J) (i : ↥T) (x : ↥(cube e H)) : ‖d b j i x‖ ≤ G := by
    unfold d
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hd b j x)).trans (hg b x)
  have h := net_arithmetic reg q p (fun i => hq i.val i.property) hp ρ hρ hmean
    (fun _ i => markedCubeRow e H (p i)) d
    (fun _ i => markedCubeRow_sub e H (p i)) (fun _ i => markedCubeRow_centered e H (p i))
    (fun _ _ hu i => markedCubeRow_variable e hH (p i) (hne _ i.property)
      (hcap _ i.property) (hcount _ i.property) hu) hb (B := L+c+1)
    (by positivity) hG (mul_nonneg hG.le hη) he he' hδ
    (by rw [Fintype.card_coe]; exact hsize) (by rw [Fintype.card_coe]; exact hlarge)
  filter_upwards [h] with X hx φ hφ
  let F (n : 𝓞 K) (_ : ↥T) (x : ↥(cube e H)) := g (Ideal.Quotient.mk q n) x * φ n x
  have hF (n : 𝓞 K) (hn : n ∈ A X) (hn' : 0 < ρ (Ideal.Quotient.mk q n)) : ∃ j, ∀ i x,
      ‖F n i x - d (Ideal.Quotient.mk q n) j i x‖ ≤ G * η := by
    obtain ⟨j,hj⟩ := hφ n hn hn'
    refine ⟨j,fun i x => ?_⟩
    unfold F d
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (hg _ _) (hj x) (norm_nonneg _) hG.le
  have hs := hx F hF
  simp only [p,F,markedCubeRow_average] at hs
  exact hs.trans_eq (by ring)

end SarnakK.OrdinaryLaw
