module

public import SarnakK.SignBridgeHorizontalPair
public import SarnakK.MarkWaveRepresentatives

/-!
# Counting bad marks for a finite family of horizontal forms
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
variable {ι : Type*}

/-- Each form may choose a separate integer approximant for each mark. -/
def badLabels (e : Coordinates K) (r : ℕ) (F : Finset ι) (f : ι → V → ℝ)
    (W : Set V) (D : Finset ℕ) (B : ℝ) (P : Finset (𝓞 K)) : Finset (𝓞 K) :=
  P.filter fun q => ∃ i ∈ F, ∃ d ∈ D, Marked e r (f i) W d B q

theorem single_bad_card (e : Coordinates K) (A : BallSupply K)
    {r Q : ℕ} {B H : ℝ} {P : Finset (𝓞 K)} {f : V → ℝ} {W : Set V} {d : ℕ}
    {z : V} (hP : P ⊆ A.T Q) (hB : 0 ≤ B) (hW : Metric.closedBall z H ⊆ W)
    (hfit : ∀ p ∈ P, ∀ q ∈ P, ‖timeMul e p‖ * (‖timeMul e q‖ * radius r B) ≤ H)
    (h : ¬ Relation r f W d B) :
    (P.filter (Marked e r f W d B)).card ≤ dK := by
  by_cases hn : (P.filter (Marked e r f W d B)).Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨hpP,hpm⟩ := Finset.mem_filter.mp hp
    have hp' := (A.bounds _ p (hP hpP)).1
    refine le_trans (Finset.card_le_card ?_) (rational_fibre_bound (A.T Q)
      (fun q hq => (A.bounds _ q hq).1) (A.inj _) (hP hpP))
    intro q hq
    obtain ⟨hqP,hqm⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨hP hqP,?_⟩
    by_contra hne
    exact h (relation_of_pair e (A.bounds _ q (hP hqP)).1 hp' hne hB hW
      (hfit q hqP p hpP) hqm hpm)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]
    exact Nat.zero_le _

theorem bad_labels_card (e : Coordinates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : BallSupply K) {r Q : ℕ} {B H : ℝ} {P : Finset (𝓞 K)}
      {F : Finset ι} {f : ι → V → ℝ} {W : Set V} {D : Finset ℕ} {z : V},
      P ⊆ A.T Q → 0 ≤ B → Metric.closedBall z H ⊆ W →
      (C*Q)^2 * radius r B ≤ H →
      (∀ i ∈ F, ∀ d ∈ D, ¬ Relation r (f i) W d B) →
      (badLabels e r F f W D B P).card ≤ F.card * D.card * dK := by
  obtain ⟨C,hC,hm⟩ := MarkWave.multiplier_bound e
  refine ⟨C,hC,?_⟩
  intro A r Q B H P F f W D z hP hB hW hfit h
  have hfit' (p : 𝓞 K) (hp : p ∈ P) (q : 𝓞 K) (hq : q ∈ P) :
      ‖timeMul e p‖ * (‖timeMul e q‖ * radius r B) ≤ H := by
    rw [← mul_assoc]
    refine le_trans ?_ hfit
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hm A Q p (hP hp)) (hm A Q q (hP hq))
      (norm_nonneg _) (by positivity)) (radius_pos r hB).le
  let U (a : ι × ℕ) := P.filter (Marked e r (f a.1) W a.2 B)
  have hU (a : ι × ℕ) (ha : a ∈ F ×ˢ D) : (U a).card ≤ dK := by
    obtain ⟨hi,hd⟩ := Finset.mem_product.mp ha
    exact single_bad_card e A hP hB hW hfit' (h _ hi _ hd)
  have hs : badLabels e r F f W D B P ⊆ (F ×ˢ D).biUnion U := by
    intro q hq
    obtain ⟨hp,i,hi,d,hd,hm⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_biUnion.mpr ⟨(i,d),Finset.mem_product.mpr ⟨hi,hd⟩,
      Finset.mem_filter.mpr ⟨hp,hm⟩⟩
  rw [← Finset.card_product]
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul _ _ _ hU)

end SarnakK.Horizontal
