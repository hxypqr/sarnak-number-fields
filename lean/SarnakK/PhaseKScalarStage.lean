module

public import SarnakK.PhaseKScalarBook

/-!
# Embedding polynomial phases into the rank-zero lifting theorem
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open PrimeTransfer PrimeTransfer.ArchPeriod PrimeTransfer.MarkGraph Hecke Filter OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K



local notation "J" => Fin (Module.finrank ℚ K)
variable {I P : Finset (𝓞 K)}

theorem ScalarEdge.symm {e : Coordinates K} {h : ℝ} {U : ↥I → MvPolynomial J ℝ}
    {s D p q : ℕ} {a : (↥I × ↥P) × (↥I × ↥P)} (ha : ScalarEdge e U h s D p q a) :
    ScalarEdge e U h s D p q a.swap := by
  obtain ⟨hq,hq',Q,hQ,hb⟩ := ha
  refine ⟨hq,hq',-Q,?_,fun t ht => ?_⟩
  · simpa using hQ
  · specialize hb t (Or.symm ht)
    have hneg : intEval (-Q) t = -intEval Q t :=
      map_neg (eval₂Hom (Int.castRingHom ℝ) t) Q
    simp only [Prod.fst_swap,Prod.snd_swap,hneg]
    rw [← abs_neg]
    convert hb using 2
    ring

def scalarLaw : SkewLaw 0 where
  B := 0
  alt := fun _ => rfl
  int := fun _ _ => ⟨0,by simp⟩
  scale := 0
  pos := le_rfl
  bound := by simp

open TwoStep

set_option maxHeartbeats 900000 in
theorem scalar_book {e : Coordinates K} {h : ℝ} {U : ↥I → MvPolynomial J ℝ}
    {s D p q : ℕ} (hh : 0 < h) (hD : 1 ≤ D)
    (hu : ∀ i, (U i).totalDegree ≤ s) {G : Arcs I P}
    (hg : ∀ a ∈ G, ScalarEdge e U h s D p q a) :
    ∃ (A : Stage e 0) (W : EdgeBook e 0 I P) (z : 𝓞 K → MvPolynomial J ℝ),
      A.h = h ∧ A.d = s ∧ A.law.scale = 0 ∧ Model A I z 1 ∧
      (∀ x : ↥I, z x.val = C (q:ℝ)*U x) ∧ LocalBook W A G ((D:ℝ)^p) := by
  let z : 𝓞 K → MvPolynomial J ℝ := fun x => if hx : x ∈ I then C (q:ℝ)*U ⟨x,hx⟩ else 0
  have hz : ∀ x : ↥I, z x.val = C (q:ℝ)*U x := fun x => dite_eq_left x.property
  let A : Stage e 0 := ⟨scalarLaw,h,hh,s,1,one_ne_zero,fun x t => (0,eval t (z x))⟩
  have hm : Model A I z 1 := by
    refine ⟨zero_le_one,fun x hx => ⟨?_,fun _ => rfl⟩,fun _ _ i => Fin.elim0 i⟩
    rw [hz ⟨x,hx⟩]
    exact (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact hu ⟨x,hx⟩)
  choose! Q hQ hb using fun a ha => (hg a ha).2.2
  let W : EdgeBook e 0 I P := {
    u := fun _ => 0
    D := Q
    E := fun a t => (0,(q:ℝ) * (eval (timeMul e a.1.2.val t) (U a.1.1) -
        eval (timeMul e a.2.2.val t) (U a.2.1)) - intEval (Q a) t) }
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  refine ⟨A,W,z,rfl,rfl,rfl,hm,hz,rfl,one_le_pow₀ hD',hQ,?_,?_⟩
  · intro a ha t
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · simp only [Function.comp_apply,A,W,scalarLaw,mul,right,hz,map_mul,eval_C,
        LinearMap.zero_apply]
      ring
  · intro a ha t ht
    exact ⟨by simp [W]; positivity,hb a ha t (.inl ht)⟩

end SarnakK.SimLift
