module

public import SarnakK.KaiKBoxComparison
public import SarnakK.KaiKBoxWeyl

/-!
# Restoring the original real parameter in a two-step comparison
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw PrimeTransfer Filter MvPolynomial Horizontal

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

local notation "J" => Fin dK
local notation "V" => (Fin dK → ℝ)

open SimLift MarkWave.Lifting MixedCentral TwoStep

private theorem raw_ext (e : Coordinates K) {P Q : MvPolynomial J ℝ}
    (h : ∀ t : G, eval (rawTime e t) P = eval (rawTime e t) Q) : P = Q := by
  have he (x : J → ℝ) : eval x (P-Q) = 0 := by
    let s := (P-Q).totalDegree
    obtain ⟨A,_,hg⟩ := grid_growth J s
    have hn (v : J → Fin (s+1)) : |eval (fun j => ((v j).val:ℝ)) (P-Q)| ≤ 0 := by
      let t := e.symm fun j => ((v j).val:ℤ)
      have ht : rawTime e t = fun j => ((v j).val:ℝ) := by
        funext j
        change ((e t j:ℤ):ℝ) = ((v j).val:ℝ)
        simp [t]
      rw [← ht,map_sub,h,sub_self,abs_zero]
    have hb := hg (P-Q) le_rfl 0 (max 1 ‖x‖) le_rfl (le_max_left _ _) hn x (le_max_right _ _)
    simpa only [mul_zero,zero_mul,abs_nonpos_iff] using hb
  exact sub_eq_zero.mp (MvPolynomial.funext (fun x => by rw [he,map_zero]))

def originalParameter (e : Coordinates K) (m : G) (d : ℕ) (x : V) :=
  (d:ℝ)⁻¹ • (x - rawTime e (m - d*firstPoint e))

theorem cubeParameter_original (e : Coordinates K) (m : G) {d : ℕ} (hd : 0 < d) (x : V) :
    cubeParameter e m d (originalParameter e m d x) = x := by
  unfold cubeParameter originalParameter
  rw [smul_inv_smul₀ (by positivity : (d:ℝ) ≠ 0), add_sub_cancel]

/-- Polynomial denominators only see the step, even when m is very large.
Use the existing integer-cube identity and polynomial uniqueness to pass
from the parameter lattice to all real points. -/
theorem original_integral (e : Coordinates K) (m : G) {d s : ℕ} (hd : 0 < d)
    {f : V → ℝ} (hf : IntFn s f) :
    IntFn s (fun x => (d:ℝ)^s * f (originalParameter e m d x)) := by
  obtain ⟨P,hP,he⟩ := hf
  let z := m - d*firstPoint e
  obtain ⟨Q,hQ,h⟩ := clear_cube e 0 z d s P hP
  let φ := MvPolynomial.map (Int.castRingHom ℝ) (σ := J)
  have hid : rescale (rawTime e z) (d:ℝ) (φ Q) = C ((d:ℝ)^s) * φ P := by
    apply raw_ext e
    intro t
    rw [cube_rescale_eval, map_mul,eval_C]
    unfold φ
    rw [eval_map,eval_map]
    have h' := h t
    rw [zero_add] at h'
    exact h'
  refine ⟨Q,hQ,?_⟩
  intro x
  let y := originalParameter e m d x
  have h₀ : rawTime e z + (d:ℝ) • y = x := cubeParameter_original e m hd x
  have ht := congrArg (eval y) hid
  rw [rescale_eval,h₀,map_mul,eval_C] at ht
  unfold φ at ht
  rw [eval_map,eval_map] at ht
  change (d:ℝ)^s * f y = intEval Q x
  rw [he]
  exact ht.symm

/-- The horizontal and central degrees differ by a factor of two, exactly
matching the weights of the dilation. -/
theorem original_pair (e : Coordinates K) (m : G) {r d s N : ℕ} (hd : 0 < d)
    {R : V → (Fin r → ℝ) × ℝ} (hR : IntegralPair s (amplify N ∘ R)) :
    IntegralPair s (amplify (d^s*N) ∘ (R ∘ originalParameter e m d)) := by
  constructor
  · intro i
    have h := original_integral e m hd (hR.1 i)
    simpa only [Function.comp_apply,amplify,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,Nat.cast_pow,
      mul_assoc] using h
  · have h := original_integral e m hd hR.2
    simpa only [Function.comp_apply,amplify,Nat.cast_mul,Nat.cast_pow,
      pow_add,mul_pow,← sq,mul_assoc] using h

end SarnakK.PrimeTransfer.MarkGraph
