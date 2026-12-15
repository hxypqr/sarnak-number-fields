module

public import SarnakK.OrdinaryObservation

/-!
# Recovering the common observation with public residue data

The alignment class is fixed modulo m. The weights and the entire
dictionary of hypothetical rows can depend on a finer public residue
modulo q, including the marks from earlier stages. No conditioning on
the true upper word is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open Filter
open scoped Classical NumberField BigOperators

variable {K : Type} [Field K] [NumberField K]
  {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {S : ℝ → Finset (𝓞 K)} {D : ℝ → ℝ}

theorem public_aligned_of_envelope (reg : RegularWindows S D)
    (q m : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ q)] [Fintype (𝓞 K ⧸ m)]
    (hm : q ≤ m) (a : 𝓞 K ⧸ m)
    (p : I → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ p i)]
    (hq : ∀ i, IsCoprime q (p i)) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (v : V → 𝓞 K) (W : (𝓞 K ⧸ q) → V → ℝ) (A : (𝓞 K ⧸ q) → J → V → I → ℝ)
    {E : ℝ} (h : ∀ b, Ideal.Quotient.factor hm b = a → HasEnvelope p v (W b) (A b) readWord E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∀ (j : 𝓞 K → J) (y : 𝓞 K → V → Set.Icc (-1 : ℝ) 1)
      (F : 𝓞 K → V → I → ℝ),
    (∀ n, Ideal.Quotient.mk m n = a → ∀ x i, n + v x ∈ p i →
      A (Ideal.Quotient.mk q n) (j n) x i = F n x i) →
    (Ideal.absNorm m : ℝ) *
      (∑ n ∈ S R, if Ideal.Quotient.mk m n = a then
        fitGap (W (Ideal.Quotient.mk q n)) (rowMark p v n)
          (A (Ideal.Quotient.mk q n) (j n)) (F n) (readWord (y n)) else 0) ≤
      ((S R).card : ℝ) * E + δ * D R := by
  have hex (b : 𝓞 K ⧸ q) : ∃ g : (∀ i, 𝓞 K ⧸ p i) → ℝ,
      Ideal.Quotient.factor hm b = a → (𝔼 z, g z) ≤ E ∧
        ∀ z j t, excess (W b) (markVector (residueHit (required p v)) z)
          (A b j) (readWord t) ≤ g z := by
    by_cases hb : Ideal.Quotient.factor hm b = a
    · obtain ⟨g, hg⟩ := h b hb
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => 0, fun he => (hb he).elim⟩
  choose g hg using hex
  filter_upwards [IdealLaw.window_aligned reg q p hq hp m hm a g
    (fun b hb => (hg b hb).1) hδ] with R hR
  intro j y F hit
  rw [← ideal_quotient_card m]
  refine hR (fun n => fitGap (W (Ideal.Quotient.mk q n)) (rowMark p v n)
    (A (Ideal.Quotient.mk q n) (j n)) (F n) (readWord (y n))) ?_
  intro n hn
  have hk : markVector (residueHit (required p v)) (starts p n) = rowMark p v n :=
    funext fun x => funext fun i => mark_eq_divisibility p v n x i
  have hb : Ideal.Quotient.factor hm (Ideal.Quotient.mk q n) = a := by
    rw [Ideal.Quotient.factor_mk, hn]
  have he := (hg _ hb).2 (starts p n) (j n) (y n)
  rw [hk, excess_at_hits _ _ _ (F n) _ (fun x i hne => hit n hn x i
    (by by_contra hni; exact hne (ite_eq_right hni)))] at he
  exact he

end SarnakK.RecordFit
