module

public import SarnakK.PrimeEnvelope
public import SarnakK.WindowLaw
public import SarnakK.Transversal
public import SarnakK.RecordCost

/-!
# The common observation in ordinary number-field averages

Fix the prime ideals and the block size before sending the ordinary
cutoff to infinity. The record and true word can be chosen anew at
every start, even after the cutoff is known. No independence of the
word is used. Only the finite collection of hypothetical rows is fixed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open Filter Topology
open scoped Classical NumberField BigOperators

variable {K : Type} [Field K] [NumberField K]
  {I V J : Type} {S : ℝ → Finset (𝓞 K)} {D : ℝ → ℝ}

def rowMark (p : I → Ideal (𝓞 K)) (v : V → 𝓞 K) (n : 𝓞 K) (x : V) (i : I) : ℝ :=
  if n + v x ∈ p i then (Ideal.absNorm (p i) : ℝ) else 0

def readWord (y : V → Set.Icc (-1 : ℝ) 1) (x : V) : ℝ := (y x : ℝ)

variable [Fintype I] [Fintype V]

/-- The three terms are the error of the common observation, minus
four times the two-row error and twice the single-row error. -/
def fitGap (W : V → ℝ) (k A F : V → I → ℝ) (Y : V → ℝ) : ℝ :=
  sites W (fun v => fit (k v) (fun _ => common (A v)) (Y v)) -
  4 * sites W (fun v => doubleFit (k v) (F v) (Y v)) -
  2 * sites W (fun v => fit (k v) (F v) (Y v))

/-- Volume normalization on an aligned class. No division by the
cardinality of the window or of the slice occurs. -/
def AlignedBound (S : ℝ → Finset (𝓞 K)) (D : ℝ → ℝ)
    (q : Ideal (𝓞 K)) (a : 𝓞 K ⧸ q) (p : I → Ideal (𝓞 K))
    (v : V → 𝓞 K) (W : V → ℝ) (A : J → V → I → ℝ) (E : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ R in atTop,
    ∀ (j : 𝓞 K → J) (y : 𝓞 K → V → Set.Icc (-1 : ℝ) 1)
      (F : 𝓞 K → V → I → ℝ),
    (∀ n, Ideal.Quotient.mk q n = a → ∀ x i, n + v x ∈ p i → A (j n) x i = F n x i) →
    (Ideal.absNorm q : ℝ) *
      (∑ n ∈ S R, if Ideal.Quotient.mk q n = a then
        fitGap W (rowMark p v n) (A (j n)) (F n) (readWord (y n)) else 0) ≤
      ((S R).card : ℝ) * E + δ * D R

theorem aligned_of_envelope [DecidableEq I] (reg : RegularWindows S D)
    (q : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ q)] (a : 𝓞 K ⧸ q)
    (p : I → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ p i)]
    (hq : ∀ i, IsCoprime q (p i)) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (v : V → 𝓞 K) (W : V → ℝ) (A : J → V → I → ℝ)
    {E : ℝ} (h : HasEnvelope p v W A readWord E) :
    AlignedBound S D q a p v W A E := by
  obtain ⟨g,hg,hu⟩ := h
  intro δ hδ
  filter_upwards [IdealLaw.window_upper reg q p hq hp a g hg hδ] with R hR
  intro j y F hit
  rw [← ideal_quotient_card q]
  refine hR (fun n => fitGap W (rowMark p v n) (A (j n)) (F n) (readWord (y n))) ?_
  intro n hn
  have hk : markVector (residueHit (required p v)) (starts p n) = rowMark p v n :=
    funext fun x => funext fun i => mark_eq_divisibility p v n x i
  have he := hu (starts p n) (j n) (y n)
  rw [hk, excess_at_hits W _ _ (F n) _ (fun x i hne => hit n hn x i
    (by by_contra hni; exact hne (ite_eq_right hni)))] at he
  exact he

/-- For a dyadic cube with N sites and M prime ideals, the single
and pair costs may be taken to be 2(1+c)B and 4BP²/(NM).
P denotes an *ideal norm*, not an archimedean length. -/
theorem dyadic_observation (e : Coordinates K) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ l : ℕ in atTop,
    let H : ℕ := 2^l
    let N := (H : ℝ) ^ Module.finrank ℚ K
    ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
      (p : I → Ideal (𝓞 K)) (W : ↥(cube e H) → ℝ) (A : J → ↥(cube e H) → I → ℝ)
      {P B ε : ℝ},
    let M := (Fintype.card I : ℝ)
    Function.Injective p → (∀ i, (p i).IsPrime) →
    (2 : ℝ) ^ Module.finrank ℚ K < P → P ≤ N →
    (∀ i, P ≤ (Ideal.absNorm (p i) : ℝ)) →
    (∀ i, (Ideal.absNorm (p i) : ℝ) ≤ 2 * P) →
    d * N < P * P → 0 < B → 0 < ε → ε ≤ 1/2 →
    Real.log (2 * Fintype.card J) ≤ M * ε^2 →
    (∀ x, 0 ≤ W x) → (∀ x, W x ≤ B) → (∀ j x i, |A j x i| ≤ 1) →
    ∀ {S : ℝ → Finset (𝓞 K)} {D : ℝ → ℝ}, RegularWindows S D →
    ∀ a : ModRing K H, AlignedBound S D (Ideal.span {(H : 𝓞 K)}) a p
      (fun x : ↥(cube e H) => x.val) W A
      (recordCost M (2 * (1+c) * B) (4 * B * P^2 / (N * M)) ε) := by
  obtain ⟨c,d,hc,hd,h⟩ := prime_envelope e
  have hr : Tendsto (fun l : ℕ => ((2^l : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨c,d,hc,hd,?_⟩
  filter_upwards [hr.eventually h] with l hl
  intro H N I J _ _ _ _ p W A P B ε M hinj hprime hlarge hPN hlo hhi hsep hB he he' hlog
    hW hw hA S D reg a
  have hH : 0 < H := by unfold H; positivity
  have hP : 0 < P := lt_trans (by positivity) hlarge
  have hN := hP.trans_le hPN
  have hM : 0 < M := by unfold M; positivity
  have hp0 (i : I) : p i ≠ ⊥ := by
    have ht := hP.trans_le (hlo i)
    intro hi
    simp [hi] at ht
  have hp : Pairwise (fun i j => IsCoprime (p i) (p j)) :=
    fun i j hij => prime_ideal_coprime (hprime i) (hp0 i) (hprime j) (hp0 j) (hinj.ne hij)
  have hq (i : I) : IsCoprime (Ideal.span {(H : 𝓞 K)}) (p i) := by
    apply dyadic_prime_coprime l (hprime i)
    exact_mod_cast hlarge.trans_le (hlo i)
  have : Finite (ModRing K H) := modRing_finite K hH
  letI := Fintype.ofFinite (ModRing K H)
  letI : ∀ i, Fintype (𝓞 K ⧸ p i) := fun i =>
    @Fintype.ofFinite _ ((Ideal.absNorm_ne_zero_iff _).mp
      (Ideal.absNorm_eq_zero_iff.not.mpr (hp0 i)))
  have : Nonempty ↥(cube e H) := ⟨(cube_transversal e hH).symm 0⟩
  have : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by constructor <;> norm_num⟩⟩
  have hcard : (Fintype.card ↥(cube e H) : ℝ) = N := by
    rw [Fintype.card_coe, card_cube, Nat.cast_pow]
  refine aligned_of_envelope reg _ a p hq hp _ W A ?_
  refine hl p (fun x : ↥(cube e H) => x.val) W A readWord
    (P := P) (B := B) (C := 2 * (1+c) * B) (b := 4 * B * P^2 / (N * M)) (ε := ε)
    (by unfold readWord; fun_prop) hinj hprime hP hlo hhi Subtype.val_injective ?_ hsep
    (by positivity) (by positivity) he he' hlog hW hw hA ?_ ?_
  · intro x y j
    simpa only [neg_sub_neg] using neg_cube_diameter e y x j
  · rw [hcard]
    change B * (2 * P) * (1 + c * N / P) / N ≤ 2 * (1+c) * B
    rw [div_le_iff₀ hN]
    calc
      _ = 2 * B * (P + c * N) := by field_simp; ring
      _ ≤ 2 * B * (N + c * N) :=
        mul_le_mul_of_nonneg_left (add_le_add hPN le_rfl) (by positivity)
      _ = _ := by ring
  · rw [hcard]
    change B * (2 * P * (2 * P)) / N ≤ M * (4 * B * P^2 / (N * M))
    exact le_of_eq (by field_simp; ring)

end SarnakK.RecordFit
