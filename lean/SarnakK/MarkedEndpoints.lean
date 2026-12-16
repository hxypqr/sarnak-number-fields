module

public import SarnakK.TestEnergy
public import SarnakK.LowerCancellation

/-!
# Two endpoint estimates for the ordered prime levels

At zero, only the squared fluctuation of the second mark is needed.
At the last level one may choose a single second prime box after seeing
the entire test. The same choice at the first level acts on the first
family instead, before any lowering takes place.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

theorem energy_on_support (A : Test) (S : Finset (𝓞 K)) (ha : ∀ n ∉ S, A n = 0) :
    testEnergy A = harmonicMoment S A := by
  unfold testEnergy harmonicMoment
  simp only [normN, Complex.norm_natCast]
  exact tsum_eq_sum fun n hn => by simp [ha n hn]

theorem energy_on_window (A : Test) (S : Finset (𝓞 K)) (ha : ∀ n ∉ S, A n = 0)
    (h : ∀ n, ‖A n‖ ≤ 1) : testEnergy A ≤ harmonicMoment S (fun _ => 1) := by
  rw [energy_on_support A S ha]
  unfold harmonicMoment
  refine Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (norm_nonneg _)
  rw [norm_one]
  exact h n

theorem bottom_of_variance (P Q S : Finset (𝓞 K)) {M : ℝ} (hm : 0 ≤ M)
    (hone : harmonicMoment S (fun _ => 1) ≤ M ^ 2)
    (herr : harmonicMoment S (fun n => orderedMass Q 1 n - 1) ≤ 1)
    (A : Test) (ha : ∀ n ∉ S, A n = 0) (he : testEnergy A ≤ 1) :
    totalPair P Q 0 A < 2 * (M + 1) := by
  rw [totalPair_eq P Q 0 A S ha]
  rw [energy_on_support A S ha] at he
  have h₀ : harmonicMoment S (level P (orderedMass Q 1) 0) ≤
      harmonicMoment S (orderedMass Q 1) := by
    unfold harmonicMoment
    refine Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (norm_nonneg _)
    rw [level, orderedMass, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_weight_le_one _ _)
  have h₁ := h₀.trans ((harmonicMoment_centered_le S _).trans
    (mul_le_mul_of_nonneg_left (add_le_add hone herr) (by norm_num)))
  have h₂ : 0 ≤ harmonicMoment S A :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _)
  have hs := (harmonic_sq_le S (level P (orderedMass Q 1) 0) A).trans
    (mul_le_mul h₁ he h₂ (by positivity))
  apply lt_of_le_of_lt (Complex.re_le_norm _)
  by_contra! h
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (M+1)) h 2
  nlinarith only [hl, hs, hm, sq_nonneg M]

omit [NumberField K] in
private theorem vanish_off_support (A : Test) (ha : (Function.support A).Finite) :
    ∀ n ∉ ha.toFinset, A n = 0 := by
  intro n hn
  by_contra h
  exact hn (ha.mem_toFinset.mpr h)

variable {ι : Type} {I : Finset ι} {R : ι → Finset (𝓞 K)}
    (hI : I.Nonempty) (hne : ∀ i ∈ I, (R i).Nonempty)
    (hd : Set.PairwiseDisjoint (↑I) R)
    (hp : ∀ p ∈ I.biUnion R, Prime (Ideal.span {p}))

include hI hne hd hp in
theorem select_first_total (Q : Finset (𝓞 K)) (A : Test) (ha : (Function.support A).Finite) :
    ∃ i ∈ I, totalPair (I.biUnion R) Q 1 A ≤ totalPair (R i) Q 1 A := by
  obtain ⟨i, hi, h⟩ := select_mark_piece ha.toFinset I R hI hne hd hp (orderedMass Q 1) A
  refine ⟨i,hi,?_⟩
  rw [totalPair_eq _ _ _ _ _ (vanish_off_support A ha),
    totalPair_eq _ _ _ _ _ (vanish_off_support A ha)]
  exact h

include hI hne hd hp in
theorem terminal_of_pieces (P : Finset (𝓞 K)) (j : ℕ) (A : Test)
    (ha : (Function.support A).Finite) {x : ℝ}
    (h : ∀ i ∈ I, totalPair P (R i) j A < x) :
    totalPair P (I.biUnion R) j A < x := by
  obtain ⟨i, hi, hu⟩ := select_second_piece ha.toFinset P I R hI hne hd hp A j
  have h' := h i hi
  rw [totalPair_eq _ _ _ _ _ (vanish_off_support A ha)] at h' ⊢
  exact hu.trans_lt h'

end SarnakK.PrimeTransfer
