module

public import SarnakK.LawEntropyRecord

/-!
# Reindexing the fitted observation on the alignment cube

The upper set of sites can have an arbitrary finite indexing. A change
of indexing preserves both parts of the bill and the same envelope
on all hypothetical values of the target.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit
open scoped Classical BigOperators

variable {V X I : Type} [Fintype V] [Fintype X] [Fintype I] (E : X ≃ V)

theorem excess_recode (W : V → ℝ) (k A : V → I → ℝ) (t : X → Set.Icc (-1:ℝ) 1) :
    excess (W ∘ E) (k ∘ E) (A ∘ E) (readWord t) =
      excess W k A (readWord (t ∘ E.symm)) := by
  have he (f : V → ℝ → ℝ) :
      sites (W ∘ E) (fun x => f (E x) (readWord t x)) =
      sites W (fun v => f v (readWord (t ∘ E.symm) v)) :=
    Fintype.expect_equiv E _ _ fun x => by simp [readWord]
  unfold excess
  simp only [Function.comp_apply]
  rw [he (fun v y => fit (k v) (fun _ => common (A v)) y),
    he (fun v y => doubleFit (k v) (A v) y),he (fun v y => fit (k v) (A v) y)]

variable {K J : Type} [Field K] [NumberField K] {e : Coordinates K}
    {μ : Measure (TimedOrbit K)} {q : Ideal (𝓞 K)} {W : (𝓞 K ⧸ q) → ℝ}
    {T : Finset (𝓞 K)} [∀ j, Fintype (𝓞 K ⧸ principalRow T j)]
    {hq : q ≠ ⊥} {hn : ∀ j, principalRow T j ≠ ⊥} {v : V → 𝓞 K} {δ ε : ℝ}

def PrefixFitData.recode (B : PrefixFitData e μ T v W hq hn J δ ε) :
    PrefixFitData e μ T (v ∘ E) W hq hn J δ ε := by
  let A b j := B.A b j ∘ E
  let F y := B.F y ∘ E
  have he : timedBill e hq (principalRow T) hn (v ∘ E)
      (publicWeights q (v ∘ E) W) F (shiftedTarget e (v ∘ E) (predictionWord μ)) =
      timedBill e hq (principalRow T) hn v (publicWeights q v W) B.F
        (shiftedTarget e v (predictionWord μ)) := by
    funext y
    unfold timedBill
    exact congrArg₂ (· + ·)
      (congrArg (4 * ·) (Fintype.expect_equiv E _ _ fun _ => rfl))
      (congrArg (2 * ·) (Fintype.expect_equiv E _ _ fun _ => rfl))
  refine ⟨A,B.pick,F,?_,?_,?_,?_,B.meas,fun b j x i => B.bound b j (E x) i⟩
  · intro b
    obtain ⟨g,hg,hh⟩ := B.envelope b
    refine ⟨g,hg,fun z j t => ?_⟩
    exact (excess_recode E (publicWeights q v W b)
      (markVector (residueHit (required (principalRow T) v)) z) (B.A b j) t).trans_le
      (hh z j (t ∘ E.symm))
  · rw [he]
    exact B.integrable
  · rw [he]
    exact B.price
  filter_upwards [B.hit] with y hy
  exact fun x i => hy (E x) i

variable {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A G : EntropyState e R U} {Q : EntropyPublic A}

theorem EntropyRecord.nonneg (Z : EntropyRecord A G Q T hn δ) : 0 ≤ Z.ε := by
  suffices h : 0 ≤ G.law.real Set.univ * Z.ε from nonneg_of_mul_nonneg_right h G.positive
  refine le_trans (integral_nonneg fun y => ?_) Z.data.price
  let k := timedMarks e (principalRow T) hn G.site y
  have hk (x j) : 0 ≤ k x j := by
    unfold k
    rw [timedMarks_eq]
    split <;> positivity
  have ho (x j) : 0 ≤ others (k x) j :=
    Finset.expect_nonneg fun i _ => by split; exact le_rfl; exact hk x i
  refine add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ?_)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ?_)
  · exact Finset.expect_nonneg fun x _ => mul_nonneg (Q.nonneg _)
      (Finset.expect_nonneg fun j _ => mul_nonneg (mul_nonneg (hk x j) (ho x j)) (sq_nonneg _))
  exact Finset.expect_nonneg fun x _ => mul_nonneg (Q.nonneg _)
    (Finset.expect_nonneg fun j _ => mul_nonneg (hk x j) (sq_nonneg _))

end SarnakK.OrdinaryLaw
