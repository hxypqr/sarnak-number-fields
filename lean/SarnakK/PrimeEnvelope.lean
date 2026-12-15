module

public import SarnakK.WordEnvelope
public import SarnakK.IdealRows
public import SarnakK.IdealPair

/-!
# A common observation for a dyadic band of prime ideals

At the site n + v the required residue of n is -v. The two constants
are uniform over all the prime ideals, sites, records and upper words.
The bound on a pair of rows uses the norm of the product ideal, even if
the ideals have the same residue characteristic.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open Filter
open scoped BigOperators Classical NumberField

variable {K : Type} [Field K] [NumberField K]
  {I V J T : Type}

def required (p : I → Ideal (𝓞 K)) (v : V → 𝓞 K) (i : I) (x : V) : 𝓞 K ⧸ p i :=
  Ideal.Quotient.mk (p i) (-v x)

def starts (p : I → Ideal (𝓞 K)) (n : 𝓞 K) (i : I) : 𝓞 K ⧸ p i :=
  Ideal.Quotient.mk (p i) n

variable (p : I → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ p i)]

theorem mark_eq_divisibility (v : V → 𝓞 K) (n : 𝓞 K) (x : V) (i : I) :
    markVector (residueHit (required p v)) (starts p n) x i =
      if n + v x ∈ p i then (Ideal.absNorm (p i) : ℝ) else 0 := by
  simp only [markVector, residueHit, starts, required, Ideal.Quotient.eq,
    sub_neg_eq_add, ideal_quotient_card]

variable [Fintype I] [DecidableEq I] [Fintype V]

def HasEnvelope (v : V → 𝓞 K) (W : V → ℝ) (A : J → V → I → ℝ)
    (Y : T → V → ℝ) (E : ℝ) : Prop :=
  ∃ g : (∀ i, 𝓞 K ⧸ p i) → ℝ, (𝔼 z, g z) ≤ E ∧
    ∀ z j t, excess W (markVector (residueHit (required p v)) z) (A j) (Y t) ≤ g z

/-- R is the diameter bound in the chosen integral coordinates,
P the lower bound on the ideal norms. Only scalar size tests remain. -/
theorem prime_envelope (e : Coordinates K) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ R : ℝ in atTop,
    ∀ {I V J T : Type} [Fintype I] [Nonempty I] [DecidableEq I]
      [Fintype V] [Nonempty V] [Fintype J] [Nonempty J]
      [TopologicalSpace T] [CompactSpace T] [Nonempty T]
      (p : I → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ p i)]
      (v : V → 𝓞 K) (W : V → ℝ) (A : J → V → I → ℝ) (Y : T → V → ℝ)
      {P B C b ε : ℝ},
    Continuous Y → Function.Injective p → (∀ i, (p i).IsPrime) → 0 < P →
    (∀ i, P ≤ (Ideal.absNorm (p i) : ℝ)) →
    (∀ i, (Ideal.absNorm (p i) : ℝ) ≤ 2 * P) →
    Function.Injective v → (∀ x y j, |(e (v x - v y) j : ℝ)| ≤ R) →
    d * R ^ Module.finrank ℚ K < P * P →
    0 < C → 0 < b → 0 < ε → ε ≤ 1/2 →
    Real.log (2 * Fintype.card J) ≤ Fintype.card I * ε^2 →
    (∀ x, 0 ≤ W x) → (∀ x, W x ≤ B) → (∀ j x i, |A j x i| ≤ 1) →
    B * (2 * P) * (1 + c * R ^ Module.finrank ℚ K / P) / Fintype.card V ≤ C →
    B * (2 * P * (2 * P)) / Fintype.card V ≤ Fintype.card I * b →
    HasEnvelope p v W A Y (recordCost (Fintype.card I) C b ε) := by
  obtain ⟨c, hc, hr⟩ := ideal_rows e
  obtain ⟨d, hd, hn⟩ := coordinate_norm_cap e
  refine ⟨c, d, hc, hd, ?_⟩
  filter_upwards [hr, eventually_gt_atTop (0 : ℝ)] with R rows hR
  intro I V J T _ _ _ _ _ _ _ _ _ _ p _ v W A Y P B C b ε
    hY hinj hprime hP hlo hhi hv hdiam hsep hC hb he he' hlog hW hw hA hs hp
  have hp0 (i : I) : p i ≠ ⊥ := by
    have h := hP.trans_le (hlo i)
    intro hi
    simp [hi] at h
  have hneg : Function.Injective (fun x => -v x) := neg_injective.comp hv
  have hdiam' (x y : V) (j : Fin (Module.finrank ℚ K)) :
      |(e (-v x - -v y) j : ℝ)| ≤ R := by
    rw [neg_sub_neg]
    exact hdiam y x j
  refine word_envelope W (required p v) A Y hY (by positivity : 0 ≤ 2 * P)
    hC hb he he' hlog hW hw hA ?_ ?_ ?_ hs hp
  · intro i
    rw [ideal_quotient_card]
    exact hhi i
  · intro i a
    refine (rows (fun x => -v x) hneg hdiam' (p i) (hp0 i) a).trans ?_
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hP (hlo i))
  · intro i j hij a b'
    have hcop := prime_ideal_coprime (hprime i) (hp0 i) (hprime j) (hp0 j) (hinj.ne hij)
    refine ideal_pair_overlap (fun x => -v x) hneg hcop ?_ a b'
    intro x y
    have hlt := (hn R hR.le _ (hdiam' x y)).trans_lt
      (hsep.trans_le (mul_le_mul (hlo i) (hlo j) hP.le (hP.le.trans (hlo i))))
    exact_mod_cast hlt

end SarnakK.RecordFit
