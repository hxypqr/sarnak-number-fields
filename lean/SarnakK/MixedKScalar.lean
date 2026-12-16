module

public import SarnakK.MixedKRaw
public import SarnakK.PhaseKScalarStage

/-!
# Scalar lifting data for one horizontal coordinate

Projection onto a horizontal coordinate is additive. Clearing the same
denominator as the two-step comparison yields integral right polynomials.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift OrdinaryLaw MarkGraph TwoStep Flatten

variable {e : Coordinates K} {r b s : ℕ} {Z P S : Finset (𝓞 K)} {G : Arcs Z P}
  {A : Stage e r} {B H D T : ℝ}
  {Q : 𝓞 K → (Fin (Module.finrank ℚ K) → ℝ) → Fin r → ℝ}
  {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}

open MvPolynomial

set_option maxHeartbeats 1500000 in
theorem raw_scalar (hm : Model A S z H) (hraw : RawBook A G A.d b T)
    (hb : 0 < b) (hT : 1 ≤ (b:ℝ)^2*T) (hend : Ends G (fun x => x.val ∈ S)) (i : Fin r) :
    ∃ (A₀ : Stage e 0) (W : EdgeBook e 0 Z P) (z' : 𝓞 K → MvPolynomial J ℝ),
      A₀.h = A.h ∧ A₀.d = A.d ∧ A₀.law.scale = 0 ∧ Model A₀ Z z' 1 ∧
      LocalBook W A₀ G ((b:ℝ)^2*T) ∧
        ∀ x ∈ S, ∀ t, eval t (z' x) = (b:ℝ)*(A.g x t).1 i := by
  choose! p hd _ he using fun x hx => hm.horizontal x hx i
  let z' := fun x => if x ∈ S then C (b:ℝ)*p x else 0
  have hz (x : 𝓞 K) (hx : x ∈ S) (t) :
      eval t (z' x) = (b:ℝ)*(A.g x t).1 i := by
    simp only [z',ite_eq_left hx,map_mul,eval_C,he x hx]
  let A₀ : Stage e 0 := ⟨scalarLaw,A.h,A.pos,A.d,1,one_ne_zero,fun x t => (0,eval t (z' x))⟩
  have hm₀ : Model A₀ Z z' 1 := by
    refine ⟨zero_le_one,fun x _ => ⟨?_,fun _ => rfl⟩,fun _ _ j => Fin.elim0 j⟩
    by_cases hx : x ∈ S
    · rw [show z' x = C (b:ℝ)*p x from ite_eq_left hx]
      exact (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact hd x hx)
    simp [z',hx]
  have hv (a) (ha : a ∈ G) :
      ∃ (Q : MvPolynomial J ℤ) (E : (J → ℝ) → ℝ), Q.totalDegree ≤ A.d ∧
      (∀ t, eval (timeMul e a.1.2.val t) (z' a.1.1.val) =
        E t + eval (timeMul e a.2.2.val t) (z' a.2.1.val) + intEval Q t) ∧
      ∀ t ∈ A.window a.1.1.val a.1.2.val, |E t| ≤ (b:ℝ)^2*T := by
    obtain ⟨E,R,hcmp,hsmall,hR⟩ := hraw a ha
    obtain ⟨Q,hQ,hq⟩ := hR.1 i
    refine ⟨Q,fun t => (b:ℝ)*(E t).1 i,hQ,?_,?_⟩
    · intro t
      rw [hz _ (hend a ha).1,hz _ (hend a ha).2,← hq]
      have hh := congrArg (fun g => g.1 i) (hcmp t)
      simp only [Function.comp_apply,TwoStep.mul,Pi.add_apply] at hh
      simp only [Function.comp_apply,amplify,Pi.smul_apply,smul_eq_mul,hh,mul_add]
    intro t ht
    exact (norm_le_pi_norm _ i).trans (amplify_small hb hsmall t ht).1
  choose! Q E hQ he' hE using hv
  let W : EdgeBook e 0 Z P := {
    u := fun _ => 0
    D := Q
    E := fun a t => (0,E a t) }
  refine ⟨A₀,W,z',rfl,rfl,rfl,hm₀,⟨rfl,hT,hQ,?_,?_⟩,hz⟩
  · intro a ha t
    apply Prod.ext
    · exact Subsingleton.elim _ _
    simpa only [Function.comp_apply,A₀,W,scalarLaw,TwoStep.mul,right,
      LinearMap.zero_apply,add_zero] using he' a ha t
  intro a ha t ht
  refine ⟨?_,hE a ha t ht⟩
  change ‖(0 : Fin 0 → ℝ)‖ ≤ _
  rw [norm_zero]
  exact zero_le_one.trans hT

end SarnakK.PrimeTransfer.ArchPeriod
