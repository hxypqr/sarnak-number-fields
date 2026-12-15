module

public import SarnakK.ExteriorSwap
public import SarnakK.SwapAvoidance

/-!
# From dilation on two time windows to an exterior prediction

The left slice is indexed by p and its image by q. On a state of
the form D_p x the observer reads the site (p/q)j to reconstruct
the j-th sign of D_q x. Thus it is the prime q that must clear the
cutoff for the forbidden sites.

The preimage measure can depend on the pair. The left identity and
right domination are the two uses of the ordinary-law dilation
formula, the latter allowing a larger time window.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ExteriorSwap
open MeasureTheory Filter OrdinaryLaw
open scoped NumberField BigOperators

variable {K : Type} [Field K] [NumberField K]
variable {X B I : Type} [MeasurableSpace X]

def nrm (p : 𝓞 K) : ℝ := (Ideal.absNorm (Ideal.span {p}) : ℝ)

/-- The auxiliary coordinate consists of time and residues. A mark is
the slice indicator divided by the total reciprocal mass of the left
primes. The preimage measures use the same normalization. -/
structure Slices (K : Type) [Field K] [NumberField K]
    (X : Type) [MeasurableSpace X] (B I : Type) where
  μ : Measure X
  ν : Measure X
  ξ : I → Measure X
  p : I → 𝓞 K
  q : I → 𝓞 K
  primeP : ∀ i, Prime (Ideal.span {p i})
  primeQ : ∀ i, Prime (Ideal.span {q i})
  distinct : ∀ i, Ideal.span {q i} ≠ Ideal.span {p i}
  aux : X → B
  signs : X → K → ℝ
  move : I → B → B
  D : 𝓞 K → X → X
  F : X → ℝ
  M : 𝓞 K → B → ℝ
  pos : ∀ a t, 0 ≤ M a t
  left : ∀ i (g : X → ℝ), (∀ x, 0 ≤ g x) →
    Integrable (fun x => M (p i) (aux x) * g x) μ →
    nrm (p i) * (∫ x, M (p i) (aux x) * g x ∂μ) = ∫ z, g (D (p i) z) ∂ξ i
  right : ∀ i (g : X → ℝ), (∀ x, 0 ≤ g x) →
    Integrable (fun x => M (q i) (aux x) * g x) ν →
    (∫ z, g (D (q i) z) ∂ξ i) ≤ nrm (q i) * ∫ x, M (q i) (aux x) * g x ∂ν
  move_aux : ∀ i, ∀ᵐ z ∂ξ i, move i (aux (D (p i) z)) = aux (D (q i) z)
  action : ∀ i, ∀ᵐ z ∂ξ i, ∀ a ∈ ({p i, q i} : Set (𝓞 K)),
    signs (D a z) = dilate a (signs z) ∧ F (D a z) = weight .liouville a * F z

namespace Slices
variable (S : Slices K X B I) (f : B → (K → ℝ) → ℝ)

def P (i : I) (x : X) := S.M (S.p i) (S.aux x)
def Q (i : I) (x : X) := S.M (S.q i) (S.aux x)

def word (i : I) (x : X) : ℝ :=
  f (S.move i (S.aux x)) (fun j => S.signs x ((S.p i : K) / S.q i * j))

def err (x : X) := |S.F x - f (S.aux x) (S.signs x)|

theorem transport (i : I) :
    ∀ᵐ z ∂S.ξ i, |S.F (S.D (S.p i) z) - S.word f i (S.D (S.p i) z)| =
      S.err f (S.D (S.q i) z) := by
  filter_upwards [S.move_aux i, S.action i] with z ht ha
  obtain ⟨hp, fp⟩ := ha (S.p i) (by simp)
  obtain ⟨hq, fq⟩ := ha (S.q i) (by simp)
  unfold err word
  rw [ht, hp, hq, fp, fq, (PrimeTransfer.prime_sign (S.primeP i)).2,
    (PrimeTransfer.prime_sign (S.primeQ i)).2]
  have hw : (fun j => dilate (S.p i) (S.signs z) ((S.p i : K) / S.q i * j)) =
      dilate (S.q i) (S.signs z) := funext fun j =>
    swap_read (S.primeQ i) (S.primeP i) (S.signs z) j
  rw [hw]

theorem change_of_slice (i : I) {A : ℝ} (hratio : nrm (S.q i) ≤ A * nrm (S.p i))
    (ib : Integrable (fun x => S.P i x * |S.F x - S.word f i x|) S.μ)
    (iq : Integrable (fun x => S.Q i x * S.err f x) S.ν) :
    (∫ x, S.P i x * |S.F x - S.word f i x| ∂S.μ) ≤
      A * ∫ x, S.Q i x * S.err f x ∂S.ν := by
  have hn : 0 < nrm (S.p i) := by
    have h : 0 < Ideal.absNorm (Ideal.span {S.p i}) := by
      rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
      exact (S.primeP i).ne_zero
    unfold nrm
    exact_mod_cast h
  have hq : 0 ≤ ∫ x, S.Q i x * S.err f x ∂S.ν :=
    integral_nonneg fun x => mul_nonneg (S.pos _ _) (abs_nonneg _)
  apply le_of_mul_le_mul_left _ hn
  refine (S.left i (fun x => |S.F x - S.word f i x|) (fun _ => abs_nonneg _) ib).trans_le ?_
  refine (integral_congr_ae (S.transport f i)).trans_le ?_
  refine (S.right i (S.err f) (fun _ => abs_nonneg _) iq).trans ?_
  exact (mul_le_mul_of_nonneg_right hratio hq).trans_eq (by unfold Q; ring)

variable [Fintype I]

/-- Agreement off the forbidden sites determines the whole prediction. -/
theorem avoids (J E : Finset K) (hJ : 0 ∉ J)
    (hf : ∀ (t : B) (u v : K → ℝ), (∀ j ∈ J, u j = v j) → f t u = f t v)
    (hbig : ∀ i, swapCutoff J E < Ideal.absNorm (Ideal.span {S.q i}))
    {x y : X} (ht : S.aux x = S.aux y)
    (hx : ∀ j ∉ E, S.signs x j = S.signs y j) :
    predictor S.P (S.word f) x = predictor S.P (S.word f) y := by
  apply predictor_congr
  · intro i
    unfold P
    rw [ht]
  · intro i _
    unfold word
    rw [ht]
    apply hf
    intro j hj
    exact hx _ (swap_avoids J E (S.primeQ i) (S.primeP i) (S.distinct i)
      (hbig i) hj (fun h => hJ (h ▸ hj)))

theorem error [IsFiniteMeasure S.μ]
    {δ V L η A : ℝ} (hδ : 0 < δ) (hV : 0 < V) (hL : 0 < L)
    (hη : 0 < η) (hA : 0 ≤ A) (hratio : ∀ i, nrm (S.q i) ≤ A * nrm (S.p i))
    (hF : ∀ᵐ x ∂S.μ, |S.F x| ≤ 1)
    (ig : Integrable (fun x => (S.F x - predictor S.P (S.word f) x) ^ 2) S.μ)
    (ip : Integrable (fun x => (∑ i, S.P i x) - 1) S.μ)
    (ip₂ : Integrable (fun x => ((∑ i, S.P i x) - 1) ^ 2) S.μ)
    (iq₂ : Integrable (fun y => (∑ i, S.Q i y) ^ 2) S.ν)
    (ie₂ : Integrable (fun y => S.err f y ^ 2) S.ν)
    (ib : ∀ i, Integrable (fun x => S.P i x * |S.F x - S.word f i x|) S.μ)
    (iqe : ∀ i, Integrable (fun y => S.Q i y * S.err f y) S.ν)
    (hmass : S.μ.real Set.univ ≤ V ^ 2)
    (hvar : (∫ x, ((∑ i, S.P i x) - 1) ^ 2 ∂S.μ) ≤ δ ^ 2)
    (hsecond : (∫ y, (∑ i, S.Q i y) ^ 2 ∂S.ν) ≤ L ^ 2)
    (hfit : (∫ y, S.err f y ^ 2 ∂S.ν) ≤ η ^ 2) :
    (∫ x, (S.F x - predictor S.P (S.word f) x) ^ 2 ∂S.μ) ≤
      2 * (δ * V + A * (L * η)) :=
  predictor_error S.F S.P (S.word f) S.Q (S.err f) hδ hV hL hη hA hF
    (Eventually.of_forall fun _ _ => S.pos _ _) ig ip ip₂ iq₂ ie₂ ib iqe hmass
    hvar hsecond hfit (fun i => S.change_of_slice f i (hratio i) (ib i) (iqe i))

end Slices
end SarnakK.ExteriorSwap
