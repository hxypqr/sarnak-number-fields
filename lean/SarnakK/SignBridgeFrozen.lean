module

public import SarnakK.SignBridgeChain
public import SarnakK.SignBridgeScore
public import SarnakK.RaisingBridgeWindows

/-!
# Reading a longer harmonic pairing with frozen coefficients

The real multiplier is allowed to be constant on each aligned box.
Only a relative error in the reciprocal local norm is required. Its
contribution is bounded by the weighted volume of the active set.
The actual pullback tests are imposed only on individual atoms.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
local notation "dK" => Module.finrank ℚ K

def read (β : 𝓞 K → ℝ) (A : Test) (n : 𝓞 K) : ℝ := β n * (A n).re

def readPiece (β : 𝓞 K → ℝ) (p y : 𝓞 K) : Test →ₗ[ℝ] (𝓞 K → ℝ) where
  toFun A i := read β A (p*(y+i))
  map_add' _ _ := by funext n; simp [read,mul_add]
  map_smul' _ _ := by funext n; simp [read,mul_left_comm]

theorem pairing_real (Ω T : Finset (𝓞 K)) (A : Test) :
    (pairing Ω (top T) A).re =
      ∑ n ∈ Ω, markAt T n * (weight .liouville n * (A n).re) / OrdinaryLaw.mass n := by
  unfold pairing PrimeTransfer.harmonic
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hc : normN n = (OrdinaryLaw.mass n : ℂ) := by
    simp only [normN,OrdinaryLaw.mass,Complex.ofReal_natCast]
  simp only [hc,Complex.div_ofReal_re,Harmonic.top,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  ring

variable {Ω T Z : Finset (𝓞 K)} {A : 𝓞 K → ℂ} {a ρ X : ℝ} {β : 𝓞 K → ℝ}

theorem frozen_error (hm : ∀ n ∈ Z, |(OrdinaryLaw.mass n)⁻¹ - β n / X^dK| ≤
      ρ / OrdinaryLaw.mass n)
    (hs : ∀ n, ‖A n‖ ≤ a) :
    |(pairing Z (top T) A).re -
      (∑ n ∈ Z, markAt T n * (weight .liouville n * read β A n)) / X^dK| ≤
      volume T Z * (a * ρ) := by
  rw [pairing_real,Finset.sum_div,← Finset.sum_sub_distrib,volume,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro n hn
  rw [read,show markAt T n * (weight .liouville n * (A n).re) / OrdinaryLaw.mass n -
      markAt T n * (weight .liouville n * (β n * (A n).re)) / X^dK =
      markAt T n * (weight .liouville n * (A n).re) *
        ((OrdinaryLaw.mass n)⁻¹ - β n / X^dK) by ring,abs_mul,abs_mul,abs_mul,
      abs_of_nonneg (markAt_nonneg T n)]
  have hb := (Complex.abs_re_le_norm (A n)).trans (hs n)
  have hf := (mul_le_of_le_one_left (abs_nonneg (A n).re)
    (abs_weight_le_one .liouville n)).trans hb
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hf (markAt_nonneg _ _))
    (hm n hn) (abs_nonneg _) (mul_nonneg (markAt_nonneg _ _) ((abs_nonneg _).trans hb))).trans_eq
      (by ring)

def Accepts (Ω T : Finset (𝓞 K)) (D : Set Test) (a : ℝ) (long : ℝ → Prop) : Prop :=
  ∀ A, WaveCost D a A → long (pairing Ω (top T) A).re

theorem accepts_of_frozen (e : Coordinates K) (S : Set Test)
    {D : Set Test} {P h : ℕ} {L b c ε M : ℝ} (W : AtomWindow D M)
    (hs : W.sites ⊆ Ω) (hw : W.sites ⊆ annulus K (2*L) X)
    (hm : ∀ n ∈ W.sites, |(OrdinaryLaw.mass n)⁻¹ - β n / X^dK| ≤ ρ / OrdinaryLaw.mass n)
    (hε : volume T W.sites * (a * ρ) ≤ ε/2) (hb : 0 ≤ b) (hc : b*a ≤ c)
    (ht : ∀ A ∈ D, PullbackCost e S T (annulus K (2*(4*L)) (X/P)) h b (read β A)) :
    Accepts Ω T D a (LongScore e S T P h X L c ε) := by
  intro A hA
  have hz := W.support hA
  refine ⟨read β A,fun n hn => by simp [read,hz n (mt (@hw n) hn)],?_,?_⟩
  · intro p hp y hy
    exact .increase hc (hA.map (readPiece β p y) hb (fun F hf => ht F hf p hp y hy))
  · rw [pairing_eq _ (fun n hn => hz n (mt (@hs n) hn)) hz,
      ← Finset.sum_subset hw (f:=fun n => markAt T n * (weight .liouville n * read β A n))
        (fun n _ hn => by simp [read,hz n hn])]
    exact (frozen_error hm (W.sup hA)).trans hε

end SarnakK.WeightedDescent.Harmonic
