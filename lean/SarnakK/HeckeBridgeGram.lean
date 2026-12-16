module

public import SarnakK.HeckeBridgeExchange
public import SarnakK.GramSelection

/-!
# Simultaneous removal of prime bands in the harmonic pairing

Embedding each finite window in its weighted Euclidean space lets the
four-family Gram inequality operate on actual divisor fluctuations.
The sets of admissible tests may be infinite. There is no hypothesis
that the maximal correlation of a class is attained.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

def harmonicVector (S : Finset (𝓞 K)) (f : Test) : EuclideanSpace ℂ ↥S :=
  WithLp.toLp 2 (fun n : ↥S => f n.val / (Real.sqrt ‖normN n.val‖ : ℂ))

theorem harmonicVector_norm (S : Finset (𝓞 K)) (f : Test) :
    ‖harmonicVector S f‖ ^ 2 = harmonicMoment S f := by
  rw [EuclideanSpace.norm_sq_eq,harmonicMoment,
    ← Finset.sum_coe_sort S (fun n => ‖f n‖ ^ 2 / ‖normN n‖)]
  refine Finset.sum_congr rfl fun n _ => ?_
  change ‖f n.val / (Real.sqrt ‖normN n.val‖ : ℂ)‖ ^ 2 = _
  rw [norm_div,div_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (norm_nonneg _)]

theorem harmonicVector_inner (S : Finset (𝓞 K)) (f g : Test) :
    inner ℂ (harmonicVector S (fun n => conj (f n))) (harmonicVector S g) =
      harmonic S g f := by
  rw [PiLp.inner_apply,harmonic,← Finset.sum_coe_sort S (fun n => g n * f n / normN n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  change inner ℂ (conj (f n.val) / (Real.sqrt ‖normN n.val‖ : ℂ))
    (g n.val / (Real.sqrt ‖normN n.val‖ : ℂ)) = _
  rw [RCLike.inner_apply,map_div₀,starRingEnd_self_apply,Complex.conj_ofReal,
    div_mul_div_comm,← sq,← Complex.ofReal_pow,Real.sq_sqrt (norm_nonneg _),
    normN,Complex.norm_natCast,Complex.ofReal_natCast]

def bandVector (U : Finset (𝓞 K)) (A : Test) : Test :=
  fun n => (orderedMass U 1 n - 1) * A n

theorem bandVector_norm (S U : Finset (𝓞 K)) (A : Test) :
    ‖harmonicVector S (fun n => conj (bandVector U A n))‖ ^ 2 =
      harmonicMoment S (bandVector U A) := by
  rw [harmonicVector_norm]
  simp only [harmonicMoment,RCLike.norm_conj]

set_option maxHeartbeats 1700000 in
theorem band_gram_choice {ι : Type*} (s : Finset ι) (P Q : Finset (𝓞 K))
    (S : Fin 4 → Finset (𝓞 K)) (U : Fin 4 → ι → Finset (𝓞 K))
    (D : Fin 4 → ι → Set Test) (w : ι → ℝ)
    {C δ B M F τ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hu : ∀ a, ∀ i ∈ s, ∀ p ∈ U a i, Prime (Ideal.span {p}))
    (hup : ∀ a, ∀ i ∈ s, ∀ p ∈ U a i, ∀ q ∈ P, Ideal.span {q} ≠ Ideal.span {p})
    (huq : ∀ a, ∀ i ∈ s, ∀ p ∈ U a i, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p})
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hcomp : ∀ a, ∀ i ∈ s, w i ≤ B * realMass (U a i))
    (hM : ∀ a, ∑ i ∈ s, realMass (U a i) ≤ M)
    (hf : ∀ a, harmonicMoment (S a) (level P (orderedMass Q 1) 1) ≤ F)
    (hne : ∀ a i, (D a i).Nonempty)
    (hs : ∀ a, ∀ i ∈ s, ∀ X ∈ D a i, ∀ n ∉ S a, X n = 0)
    (hd : ∀ a, ∀ i ∈ s, ∀ X ∈ D a i,
      realMass (U a i) * harmonicMoment (S a) (bandVector (U a i) X) ≤ C)
    (ho : ∀ a, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ X ∈ D a i, ∀ Y ∈ D a j,
      ‖harmonic (S a) (fun n => conj (bandVector (U a j) Y n)) (bandVector (U a i) X)‖ ≤ δ)
    (hbudget : 4 * (B * ((C + δ * M) * F)) < (∑ i ∈ s, w i) * τ ^ 2) :
    ∃ i ∈ s, ∀ a, ∀ X ∈ D a i, |bandLoss P Q (U a i) X| ≤ τ := by
  let f (a : Fin 4) := harmonicVector (S a) (level P (orderedMass Q 1) 1)
  let x (a : Fin 4) (i : ι) (X : Test) :=
    harmonicVector (S a) (fun n => conj (bandVector (U a i) X n))
  let V (a : Fin 4) (i : ι) := realMass (U a i)
  have hV (a : Fin 4) (i : ι) (_ : i ∈ s) : 0 ≤ V a i :=
    Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (norm_nonneg _)
  have hf' (a : Fin 4) : ‖f a‖ ^ 2 ≤ F := by
    unfold f
    rw [harmonicVector_norm]
    exact hf a
  have h := four_family_gram_selection (E := fun a => EuclideanSpace ℂ ↥(S a))
    s w V f (fun a i => x a i '' D a i) hC hδ hB hτ hw hV hcomp hM hf'
    (fun a i => (hne a i).image _) (by
      intro a i hi y hy
      obtain ⟨X,hX,rfl⟩ := hy
      unfold x
      rw [bandVector_norm]
      exact hd a i hi X hX) (by
      intro a i hi j hj hij y hy z hz
      obtain ⟨X,hX,rfl⟩ := hy
      obtain ⟨Y,hY,rfl⟩ := hz
      unfold x
      rw [harmonicVector_inner]
      exact ho a i hi j hj hij X hX Y hY) hbudget
  obtain ⟨i,hi,hsel⟩ := h
  refine ⟨i,hi,fun a X hX => ?_⟩
  have hb := hsel a (x a i X) ⟨X,hX,rfl⟩
  unfold x f at hb
  rw [harmonicVector_inner] at hb
  rw [bandLoss_eq _ _ _ _ X (hs a i hi X hX) hp hq (hu a i hi) (hup a i hi) (huq a i hi)]
  exact (Complex.abs_re_le_norm _).trans hb

end SarnakK.PrimeTransfer
