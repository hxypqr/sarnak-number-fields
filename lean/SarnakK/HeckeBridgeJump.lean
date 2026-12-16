module

public import SarnakK.HeckeBridgeExchange
public import SarnakK.RaisingBridgeMoments

/-!
# A change of lower length for a doubly marked correlation

The earlier bands U,V are used only through the removal of their
individual marks. A failed transfer would let one subtract admissible
upper approximations until the harmonic energy became negative.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable {P Q U V : Finset (𝓞 K)} {A C : 𝓞 K → ℂ} {δ M ε : ℝ}

theorem band_energy_lower (S : Finset (𝓞 K)) (hδ : 0 < δ) (hM : 0 < M)
    (he : ε ≤ δ / 4) (ha : δ / 2 ≤ totalPair P Q 1 A)
    (hu : |bandLoss P Q U A| ≤ ε)
    (hout : ∀ n ∉ S, lower U A n = 0)
    (hmass : harmonicMoment S (level P (orderedMass Q 1) 1) ≤ M) :
    (δ / 4)^2 / M ≤ testEnergy (lower U A) := by
  have h := (abs_le.mp hu).1
  unfold bandLoss at h
  have h' : δ / 4 ≤ totalPair P Q 1 (lower U A) := by linarith only [h,ha,he]
  rw [totalPair_eq _ _ _ _ S hout] at h'
  rw [div_le_iff₀ hM,mul_comm _ M]
  refine ((pow_le_pow_left₀ (by positivity : 0 ≤ δ / 4)
    (h'.trans (Complex.re_le_norm _)) 2).trans (harmonic_sq_le S _ _)).trans ?_
  rw [← energy_on_support _ _ hout]
  exact mul_le_mul_of_nonneg_right hmass (testEnergy_nonneg _)

theorem band_energy_drop (hu : ∀ p ∈ U, Prime (Ideal.span {p}))
    (ha : (Function.support A).Finite) (hc : (Function.support C).Finite)
    (h : |testCross A (lower U C) - testEnergy (lower U A)| +
      max 0 (testEnergy (lower U C) - testEnergy (lower U A)) ≤ ε) :
    testEnergy (A - lower U C) ≤ testEnergy A - testEnergy (lower U A) + 2 * ε := by
  have he := testEnergy_sub A _ ha (finite_lower U hu C hc) 1
  rw [one_smul,mul_one,one_pow,one_mul] at he
  have h₁ := neg_le_abs (testCross A (lower U C) - testEnergy (lower U A))
  have h₂ := le_max_right (0 : ℝ) (testEnergy (lower U C) - testEnergy (lower U A))
  have h₃ := le_max_left (0 : ℝ) (testEnergy (lower U C) - testEnergy (lower U A))
  linarith only [he,h,h₁,h₂,h₃]

/-- One upper model for the current test, giving a new test at the
original length and a candidate at the longer length. -/
structure JumpModel (P Q U V : Finset (𝓞 K)) (A : Test) (next target : Set Test)
    (ε : ℝ) where
  C : Test
  finite : (Function.support C).Finite
  raise : |testCross A (lower U C) - testEnergy (lower U A)| +
    max 0 (testEnergy (lower U C) - testEnergy (lower U A)) ≤ ε
  left : |bandLoss P Q V (lower U C)| ≤ ε
  right : |bandLoss P Q U (lower V C)| ≤ ε
  diff : A - lower U C ∈ next
  longer : lower V C ∈ target

theorem RoundedLift.jump_error {e G : ℝ}
    (L : RoundedLift U A C e G)
    (hne : U.Nonempty) (hu : ∀ p ∈ U, Prime (Ideal.span {p}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑U)
    (hsize : ∀ p ∈ U, ∀ q ∈ U, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p)
    (ha : (Function.support A).Finite) (he : 0 ≤ e) (he' : e ≤ 1) (hG : 0 ≤ G)
    (hcard : 2 * G ^ 2 ≤ e * (U.card : ℝ)) (herr : 5 * (4 * e * G + 4 * e) ≤ ε) :
    |testCross A (lower U C) - testEnergy (lower U A)| +
      max 0 (testEnergy (lower U C) - testEnergy (lower U A)) ≤ ε := by
  have h := (L.raising hne hu hi hsize ha he he' hG hcard).trans herr
  linarith only [h,abs_nonneg (testEnergy C - testEnergy (lower U A))]

set_option maxHeartbeats 1300000 in
theorem length_jump {m : ℕ} {W : ℕ → Set Test} {target : Set Test}
    (hu : ∀ p ∈ U, Prime (Ideal.span {p}))
    (hδ : 0 < δ) (hM : 0 < M) (hε : 0 ≤ ε)
    (he : ε ≤ δ / 4) (he' : 4 * ε ≤ (δ / 4)^2 / M)
    (hbudget : 12 * (m : ℝ) * ε ≤ δ)
    (hstart : A ∈ W 0) (ha : (Function.support A).Finite)
    (hlarge : 3 * δ / 4 ≤ totalPair P Q 1 A)
    (hsteps : testEnergy A < (m : ℝ) * ((δ / 4)^2 / M / 2))
    (hstep : ∀ n < m, ∀ X ∈ W n, (Function.support X).Finite →
      δ / 2 ≤ totalPair P Q 1 X →
      |bandLoss P Q U X| ≤ ε ∧
      (∃ S : Finset (𝓞 K), (∀ x ∉ S, lower U X x = 0) ∧
        harmonicMoment S (level P (orderedMass Q 1) 1) ≤ M) ∧
      Nonempty (JumpModel P Q U V X (W (n+1)) target ε)) :
    ∃ Y ∈ target, ε < totalPair P Q 1 Y := by
  by_contra! hnone
  let d := (δ / 4)^2 / M / 2
  have iter (n : ℕ) (hn : n ≤ m) : ∃ X ∈ W n, (Function.support X).Finite ∧
      3 * δ / 4 - 3 * (n : ℝ) * ε ≤ totalPair P Q 1 X ∧
      testEnergy X ≤ testEnergy A - (n : ℝ) * d := by
    induction n with
    | zero => exact ⟨A,hstart,ha,by simpa using hlarge,by simp⟩
    | succ n ih =>
      obtain ⟨X,hX,hf,hscore,hen⟩ := ih (by omega)
      have hnm : (n : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
      have hpos : δ / 2 ≤ totalPair P Q 1 X := by
        linarith only [hscore,hbudget,mul_le_mul_of_nonneg_right hnm hε]
      obtain ⟨hrem,⟨S,hout,hmass⟩,⟨D⟩⟩ := hstep n hn X hX hf hpos
      have hl := band_energy_lower S hδ hM he hpos hrem hout hmass
      have hd := band_energy_drop hu hf D.finite D.raise
      have hcmp := (abs_le.mp (same_destination P Q U V D.C D.left D.right)).2
      have hsmall := hnone _ D.longer
      have hc := finite_lower U hu D.C D.finite
      refine ⟨_,D.diff,finite_test_sub _ _ hf hc,?_,?_⟩
      · rw [totalPair_sub _ _ _ _ _ hf hc,Nat.cast_succ]
        linarith only [hscore,hcmp,hsmall]
      · rw [Nat.cast_succ]
        unfold d at hen ⊢
        linarith only [hen,hd,hl,he']
  obtain ⟨X,_,_,_,h⟩ := iter m le_rfl
  unfold d at h
  linarith only [h,hsteps,testEnergy_nonneg X]

end SarnakK.PrimeTransfer
