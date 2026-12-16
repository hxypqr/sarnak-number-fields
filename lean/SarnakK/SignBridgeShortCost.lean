module

public import SarnakK.SignBridgeShortErase
public import SarnakK.SignBridgeWrite

/-!
# Uniform removal for harmonic tests represented on smaller cubes

Only a covering bound on the unmarked words and a normalized volume
bound are needed. The words may be chosen independently after all
residues and the harmonic window have been fixed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical NumberField

variable {K J : Type} [Field K] [NumberField K] {e : Coordinates K} {H : ℕ}
    {A T Ω : Finset (𝓞 K)} {z : ModRing K H}
    {D : J → ↥(cube e H) → ℂ} {B : Set (↥(cube e H) → ℝ)}
    {η W δ s a ε : ℝ} {U : Set (𝓞 K → ℂ)}

def Represents (e : Coordinates K) (H : ℕ) (A : Finset (𝓞 K)) (z : ModRing K H)
    (s : ℝ) (U : Set (𝓞 K → ℂ)) (B : Set (↥(cube e H) → ℝ)) : Prop :=
  ∀ X ∈ U, ∃ F, Written e H A z s X F ∧ ∀ n ∈ alignedClass H A z, F n ∈ B

theorem Represents.remove (h : Represents e H A z s U B) (j : Addresses e H A z Ω)
    (hb : ∀ f ∈ B, ∀ x, |f x| ≤ 1) (hD : WordNet B D η)
    (hr : PlainRemoval e H T A z D η W δ) (hδ : 0 ≤ δ) (hW : 0 ≤ W)
    (hs : a^2 * (s^2 * (δ * (A.card + W))) ≤ ε) : RemovalAtoms Ω T U a ε := by
  refine ⟨_,by positivity,hs,?_⟩
  intro X hX Y hY
  obtain ⟨F,hF,hf⟩ := h X hX
  obtain ⟨G,hG,hg⟩ := h Y hY
  rw [defect,hF.project_eq j,hG.project_eq j]
  unfold PlainRemoval at hr
  exact hr.pair s F G (fun n x => ((F n x * G n x : ℝ) : ℂ))
    (fun n hn => hD.product (hf n hn) (hg n hn) (hb _ (hg n hn)))
    (fun _ _ _ => one_mul _) j.lift (multiplier Ω T) (j.act T)

set_option maxHeartbeats 1400000 in
theorem remove_smaller (e : Coordinates K) (Q : BallSupply K) (r k : ℕ)
    {M C ε : ℝ} (hM : 0 < M) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, P ≤ 2^(r*bandIndex P) * 2^m →
    ∀ {J : Type} [Fintype J] [Nonempty J] {B : Set (↥(cube e (2^m)) → ℝ)}
      {D : J → ↥(cube e (2^m)) → ℂ}, WordNet B D (wordMesh P) →
      (∀ f ∈ B, ∀ x, |f x| ≤ 1) → (Fintype.card J : ℝ) ≤ (P:ℝ)^k →
    ∀ {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ}, RegularWindows A W →
    ∀ᶠ X in atTop, ∀ {Ω : Finset (𝓞 K)} {z : ModRing K (2^m)} {s a : ℝ} {U : Set (𝓞 K → ℂ)},
      Addresses e (2^m) (A X) z Ω → s^2 * ((A X).card + W X) ≤ M → 0 ≤ a → a ≤ C →
      Represents e (2^m) (A X) z s U B → RemovalAtoms Ω (Q.T P) U a ε := by
  let δ := ε / (C^2 * M)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [lowered_removal e Q r k hδ] with P hp m hm J _ _ B D hD hb hj A W reg
  filter_upwards [hp m hm hD hj reg,reg.pos] with X hx hW Ω z s a U hs hv ha hc h
  refine h.remove hs hb hD (hx z) hδ.le hW.le ?_
  rw [mul_left_comm (s^2) δ]
  refine (mul_le_mul (pow_le_pow_left₀ ha hc 2) (mul_le_mul_of_nonneg_left hv hδ.le)
    (by positivity) (by positivity)).trans_eq ?_
  unfold δ
  field_simp

end SarnakK.WeightedDescent.Harmonic
