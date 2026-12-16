module

public import SarnakK.SignBridgeOperator
public import SarnakK.MarkedJensen
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The real Euclidean model of a finite harmonic window

Put a factor of the reciprocal square root of the ideal norm into
each coordinate. Projection at zero is exactly zero, in agreement
with harmonic energy. Extending a vector back to the whole ring
gives a real function with finite support.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable (Ω : Finset (𝓞 K))

abbrev Space := EuclideanSpace ℝ ↥Ω

structure InWindow (A : Test) : Prop where
  real : ∀ n, (A n).im = 0
  zero : A 0 = 0
  outside : ∀ n ∉ Ω, A n = 0

def project : Test →ₗ[ℝ] Space Ω where
  toFun A := WithLp.toLp 2 fun n =>
    (A n.val).re * Real.sqrt (OrdinaryLaw.mass n.val) / OrdinaryLaw.mass n.val
  map_add' A B := by
    ext n
    simp only [Pi.add_apply,Complex.add_re,WithLp.ofLp_add,add_mul,add_div]
  map_smul' c A := by
    ext n
    simp only [Pi.smul_apply,Complex.smul_re,WithLp.ofLp_smul,
      RingHom.id_apply,smul_eq_mul,mul_assoc,mul_div_assoc]

def extend : Space Ω →ₗ[ℝ] Test where
  toFun x n := if h : n ∈ Ω then (x ⟨n,h⟩ * Real.sqrt (OrdinaryLaw.mass n) : ℝ) else 0
  map_add' x y := by
    funext n
    simp only [Pi.add_apply]
    split <;> simp [add_mul]
  map_smul' c x := by
    funext n
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp [Complex.real_smul,mul_assoc]

theorem extend_at (x : Space Ω) (n : 𝓞 K) :
    extend Ω x n =
      if h : n ∈ Ω then ((x ⟨n,h⟩ * Real.sqrt (OrdinaryLaw.mass n) : ℝ) : ℂ) else 0 := rfl

theorem extend_inside (x : Space Ω) (n : 𝓞 K) (hn : n ∈ Ω) :
    extend Ω x n = ((x ⟨n,hn⟩ * Real.sqrt (OrdinaryLaw.mass n) : ℝ) : ℂ) := by
  rw [extend_at,dite_eq_left hn]

theorem extend_inWindow (x : Space Ω) : InWindow Ω (extend Ω x) := by
  constructor
  · intro n
    rw [extend_at]
    split <;> simp
  · rw [extend_at]
    split <;> simp [OrdinaryLaw.mass]
  · intro n hn
    rw [extend_at,dite_eq_right hn]

theorem project_pair (A : Test) (x : Space Ω) :
    inner ℝ (project Ω A) x = testCross A (extend Ω x) := by
  let f := fun n => ((A n).re * (extend Ω x n).re + (A n).im * (extend Ω x n).im)
    / OrdinaryLaw.mass n
  change _ = ∑' n, f n
  have hf (n : 𝓞 K) (hn : n ∉ Ω) : f n = 0 := by
    simp [f,(extend_inWindow Ω x).outside n hn]
  rw [tsum_eq_sum hf,← Finset.sum_coe_sort,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [RCLike.inner_apply,conj_trivial]
  unfold f
  rw [extend_inside Ω x n.val n.property,Complex.ofReal_re,Complex.ofReal_im,mul_zero,add_zero]
  change x n * ((A n.val).re * Real.sqrt (OrdinaryLaw.mass n.val) /
    OrdinaryLaw.mass n.val) = _
  ring

variable {Ω} {A B : 𝓞 K → ℂ}

omit [NumberField K] in
theorem InWindow.finite (h : InWindow Ω A) : (Function.support A).Finite :=
  Ω.finite_toSet.subset (fun n hn => by_contra fun hu => hn (h.outside n hu))

theorem InWindow.recover (h : InWindow Ω A) : extend Ω (project Ω A) = A := by
  funext n
  by_cases hn : n = 0
  · subst n
    rw [(extend_inWindow Ω _).zero,h.zero]
  by_cases hm : n ∈ Ω
  · have hp := OrdinaryLaw.mass_pos hn
    rw [extend_inside Ω _ n hm]
    change (((A n).re * Real.sqrt (OrdinaryLaw.mass n) / OrdinaryLaw.mass n *
      Real.sqrt (OrdinaryLaw.mass n) : ℝ) : ℂ) = A n
    rw [div_mul_eq_mul_div,mul_assoc,← sq,Real.sq_sqrt hp.le,mul_div_cancel_right₀ _ hp.ne']
    exact Complex.ext (by simp) (by simp [h.real])
  rw [(extend_inWindow Ω _).outside n hm,h.outside n hm]

theorem InWindow.pair (h : InWindow Ω B) (A : Test) :
    inner ℝ (project Ω A) (project Ω B) = testCross A B := by
  rw [project_pair,h.recover]

theorem InWindow.norm (h : InWindow Ω A) : ‖project Ω A‖^2 = testEnergy A := by
  rw [← real_inner_self_eq_norm_sq,h.pair,testCross_self]

end SarnakK.WeightedDescent.Harmonic
