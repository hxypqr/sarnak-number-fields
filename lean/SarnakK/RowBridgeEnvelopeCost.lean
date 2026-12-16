module

public import SarnakK.RowBridgeEncoded

/-!
# The top observation only pays for the upper alphabet and the suffix primes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {V T : Type} [Fintype V]
    [Fintype T] [DecidableEq T] {q : Ideal (𝓞 K)}
variable {S : Type} [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]

omit [Fintype V] in
theorem rowCode_log (E : Finset (V → ℝ)) (he : E.Nonempty) :
    Real.log (2 * (Fintype.card (RowCode p E) : ℝ)) =
      Real.log (2 * (E.card : ℝ)) + ∑ i, Real.log (Ideal.absNorm (p i)) := by
  have hn (i : Σ s, I s) : (Ideal.absNorm (p i) : ℝ) ≠ 0 := by
    rw [← ideal_quotient_card]
    positivity
  have hE := he.card_pos
  unfold RowCode
  rw [Fintype.card_prod,Fintype.card_pi,Fintype.card_coe,Nat.cast_mul,Nat.cast_prod]
  simp only [ideal_quotient_card]
  rw [mul_comm (∏ i, (Ideal.absNorm (p i) : ℝ)),← mul_assoc,Real.log_mul
    (by positivity) (Finset.prod_ne_zero_iff.mpr fun i _ => hn i),Real.log_prod (fun i _ => hn i)]

def UniformEnvelope (P : T → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ P i)]
    (v : V → 𝓞 K) (W : (𝓞 K ⧸ q) → ℝ) (J : Type) (δ : ℝ) : Prop :=
  ∀ A : (𝓞 K ⧸ q) → J → V → T → ℝ, (∀ b j x i, |A b j x i| ≤ 1) →
    ∀ b, HasEnvelope P v (publicWeights q v W b) (A b) readWord δ

set_option maxHeartbeats 1800000 in
theorem row_envelope (e : Coordinates K) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ R : ℝ in atTop,
    ∀ {V T S : Type} [Fintype V] [Nonempty V] [Fintype T] [DecidableEq T] [Nonempty T]
      [Fintype S] [DecidableEq S] {I : S → Type}
      [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
      (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]
      (P : T → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ P i)]
      (v : V → 𝓞 K) {q : Ideal (𝓞 K)} (W : (𝓞 K ⧸ q) → ℝ) (E : Finset (V → ℝ))
      {N B C b ε : ℝ},
      E.Nonempty → Function.Injective P → (∀ i, (P i).IsPrime) → 0 < N →
      (∀ i, N ≤ (Ideal.absNorm (P i) : ℝ)) → (∀ i, (Ideal.absNorm (P i) : ℝ) ≤ 2 * N) →
      Function.Injective v → (∀ x y j, |(e (v x - v y) j : ℝ)| ≤ R) →
      d * R ^ Module.finrank ℚ K < N * N →
      0 < C → 0 < b → 0 < ε → ε ≤ 1/2 →
      Real.log (2 * (E.card : ℝ)) + (∑ i, Real.log (Ideal.absNorm (p i))) ≤
        Fintype.card T * ε^2 →
      (∀ y, 0 ≤ W y) → (∀ y, W y ≤ B) →
      B * (2 * N) * (1 + c * R ^ Module.finrank ℚ K / N) / Fintype.card V ≤ C →
      B * (2 * N * (2 * N)) / Fintype.card V ≤ Fintype.card T * b →
      UniformEnvelope P v W (RowCode p E) (recordCost (Fintype.card T) C b ε) := by
  obtain ⟨c,d,hc,hd,H⟩ := prime_envelope e
  refine ⟨c,d,hc,hd,?_⟩
  filter_upwards [H] with R h
  intro V T S _ _ _ _ _ _ _ I _ _ p _ P _ v q W E N B C b ε
    hE hP hp hN hlo hhi hv hdiam hsep hC hb hε he hlog hw hW hs ht A hA y
  let _ := hE.to_subtype
  let _ : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0,by constructor <;> norm_num⟩⟩
  have htarget : Continuous (readWord (V := V)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  exact h P v _ (A y) readWord htarget hP hp hN hlo hhi hv hdiam hsep hC hb hε he
    ((rowCode_log p E hE).trans_le hlog) (fun _ => hw _) (fun _ => hW _) (hA y) hs ht

end SarnakK.OrdinaryLaw
