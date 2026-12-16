module

public import SarnakK.RowSignFinish
public import SarnakK.RowSignModel

/-!
# Individual coefficient estimates and the unchanged local comparison errors
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

variable {A : Stage e r} {W : EdgeBook e r I P}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {T E : ℝ} {k : ℕ}


open TwoStep
variable {R : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {m : ℕ}

def EdgeBook.constantRight (W : EdgeBook e r I P) : EdgeBook e r I P :=
  {W with D := fun a => C ((W.D a).coeff 0)}

theorem Clean.localBook (h : Clean W G S z d m D R) (hw : LocalBook W A G T) :
    LocalBook W.constantRight (A.reduce R) (inside G S) T := by
  refine ⟨hw.initial,hw.one,fun a _ => by simp only [EdgeBook.constantRight,totalDegree_C,Nat.zero_le],?_,
    fun a ha => hw.small _ (Finset.mem_filter.mp ha).1⟩
  intro a ha t
  have he := congrArg (eval t) (h.edge a ha)
  rw [map_sub,map_sub,realPull_eval,realPull_eval,realPoly_eval,eval_C] at he
  have hh := hw.compare a (Finset.mem_filter.mp ha).1 t
  have hx := congrArg Prod.fst hh
  refine Prod.ext hx ?_
  have hz := congrArg Prod.snd hh
  simp only [Function.comp_apply,EdgeBook.constantRight,Stage.reduce,TwoStep.mul,right,
    intEval,eval₂Hom_C] at hz ⊢
  rw [hz]
  linear_combination -he

theorem Clean.integral (h : Clean W G S z d m D R) {x : 𝓞 K} (hx : x ∈ S) :
    ∃ p : Poly, p.totalDegree ≤ d ∧ p.coeff 0 = 0 ∧ ∀ v : 𝓞 K,
      (m:ℝ) * eval (rawTime e v) (R x) = (eval (e v) p : ℝ) := by
  obtain ⟨p,hp,h₀,he⟩ := h.rational x hx
  refine ⟨p,hp,h₀,fun v => ?_⟩
  have hh := congrArg (eval (rawTime e v)) he
  rw [map_mul,eval_C,realPoly_eval] at hh
  exact hh.trans (eval_at_integers p (e v))

theorem Clean.coefficient (h : Clean W G S z d m D R) {x : 𝓞 K}
    (hx : x ∈ S) (hz : (z x).totalDegree ≤ d) (hD : 0 ≤ D)
    (a : J →₀ ℕ) (ha : a ≠ 0) : |(z x - R x).coeff a| ≤ D := by
  have hn : a.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff _).mp ha
  by_cases hd : a.degree ≤ d
  · let j : Fin d := ⟨a.degree-1,by omega⟩
    let b : Powers J (j.val+1) := ⟨a,by dsimp [j]; omega⟩
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (blocks d (z x - R x) j) b).trans (h.small x hx j)
  have hp := (totalDegree_sub _ _).trans (max_le hz (h.degree x))
  rwa [coeff_eq_zero_of_totalDegree_lt (hp.trans_lt (lt_of_not_ge hd)),abs_zero]

theorem Clean.reduced_model (h : Clean W G S z A.d m D R) {H : ℝ}
    (hs : S ⊆ I) (hm : Model A I z H) :
    Model (A.reduce R) S (z-R) H := by
  refine ⟨hm.nonneg,?_,fun x hx => hm.horizontal x (hs hx)⟩
  intro x hx
  obtain ⟨hd,he⟩ := hm.central x (hs hx)
  refine ⟨(totalDegree_sub _ _).trans (max_le hd (h.degree x)),fun t => ?_⟩
  simp only [Stage.reduce,he,Pi.sub_apply,map_sub]

theorem Lifted.unpack {H : ℝ} {b : ℕ} (h : Lifted W G S t U D z A.d b)
    (hS : S ⊆ I) (hD : 0 ≤ D) (hm : Model A I z H) (hw : LocalBook W A G T) :
    ∃ F ⊆ G, Symmetric F ∧ ∃ X ⊆ S, 1 ≤ U * X.card ∧
      X.card * (t * (P.card:ℝ)^2 / 2) ≤ (F.card:ℝ) ∧
      (∀ a ∈ F, a.1.1.val ∈ X ∧ a.2.1.val ∈ X) ∧
      ∃ m : ℕ, 0 < m ∧ m ≤ b^A.d ∧ ∃ R : 𝓞 K → PolyR,
        (∀ x, (R x).totalDegree ≤ A.d ∧ (R x).coeff 0 = 0) ∧
        (∀ x ∈ X, ∃ p : Poly, p.totalDegree ≤ A.d ∧ p.coeff 0 = 0 ∧
          C (m:ℝ)*R x = realPoly p) ∧
        (∀ x ∈ X, ∀ a : J →₀ ℕ, a ≠ 0 → |(z x - R x).coeff a| ≤ D) ∧
        Model (A.reduce R) X (z-R) H ∧ LocalBook W.constantRight (A.reduce R) F T := by
  obtain ⟨G',hg,hs,X,hX,h₁,h₂,m,hm₀,hm',R,hR⟩ := h
  have hx := hX.trans hS
  refine ⟨inside G' X,(Finset.filter_subset _ G').trans hg,hs.inside X,X,hX,h₁,h₂,
    fun _ ha => (Finset.mem_filter.mp ha).2,m,hm₀,hm',R,fun x => ⟨hR.degree x,hR.zero x⟩,
    hR.rational,?_,hR.reduced_model hx hm,?_⟩
  · exact fun x ha => hR.coefficient ha (hm.central x (hx ha)).1 hD
  exact hR.localBook
    ⟨hw.initial,hw.one,fun a ha => hw.degree a (hg ha),fun a ha => hw.compare a (hg ha),
      fun a ha => hw.small a (hg ha)⟩

end SarnakK.SimLift
