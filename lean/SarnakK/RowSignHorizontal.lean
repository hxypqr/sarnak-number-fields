module

public import SarnakK.RowSignIntegralForm
public import SarnakK.RowSignRoom

/-!
# The horizontal obstruction, or a large set with no obstruction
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

open TwoStep
open ColourMatrix (column)
variable {r d : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "Zr" => (Fin r → ℤ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

variable {e : Coordinates K}

variable {A : Stage e r} {x y z a b c p q : 𝓞 K} {T : ℝ} {k : ℕ}
    {E F : (Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ}
    {u v : Fin r → ℤ} {D P : MvPolynomial (Fin (Module.finrank ℚ K)) ℤ}

def HorizontalCase (A : Stage e r) (I : Finset (𝓞 K)) (m : ℕ) (B H : ℝ) : Prop :=
  ∃ w : Zr, w ≠ 0 ∧ (∀ i, |(w i:ℝ)| ≤ B) ∧
    ∃ S ⊆ I, m < S.card ∧ ∀ x ∈ S, Horizontal.Relation A.d
      (fun t => ∑ i, (w i:ℝ) * (A.g x t).1 i)
      (Metric.closedBall (rawTime e x) A.h) 1 H

theorem Stage.horizontal (A : Stage e r) (I : Finset (𝓞 K)) (m : ℕ) (T : ℝ) (k : ℕ) :
    HorizontalCase A I m (2*A.law.scale*⌈2*(T*2^k)⌉₊) (A.price T k) ∨
      ∃ S ⊆ I, (I \ S).card ≤ shiftCost r T k * m ∧ ∀ x ∈ S, A.Free x T k := by
  let bad (s : Zr) := I.filter fun x => Horizontal.Relation A.d (A.test x s)
    (Metric.closedBall (rawTime e x) A.h) 1 (A.price T k)
  let F := A.law.forms T k
  by_cases h : ∃ s ∈ F, m < (bad s).card
  · obtain ⟨s,hs,hb⟩ := h
    obtain ⟨w,hw,hw',he⟩ := A.law.form_witness hs
    refine Or.inl ⟨w,hw,hw',bad s,Finset.filter_subset _ _,hb,?_⟩
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    have h' : A.test x s = fun t => ∑ i, (w i:ℝ) * (A.g x t).1 i :=
      funext fun t => he _
    rwa [h'] at h
  push Not at h
  refine Or.inr ⟨I \ F.biUnion bad,Finset.sdiff_subset,?_,?_⟩
  · refine (Finset.card_le_card (show I \ (I \ F.biUnion bad) ⊆ F.biUnion bad by
      intro x hx
      obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hx
      exact Classical.byContradiction fun hh => hn (Finset.mem_sdiff.mpr ⟨hi,hh⟩))).trans ?_
    exact (Finset.card_biUnion_le_card_mul _ _ _ h).trans
      (Nat.mul_le_mul_right _ (A.law.forms_card _ _))
  intro x hx s hs hs'
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hx
  exact hn (Finset.mem_biUnion.mpr ⟨s,hs,Finset.mem_filter.mpr ⟨hi,hs'⟩⟩)

theorem Stage.scalar_free (A : Stage e 0) (x : 𝓞 K) (T : ℝ) (k : ℕ) : A.Free x T k := by
  intro s hs
  obtain ⟨w,hw,_⟩ := A.law.form_witness hs
  exact (hw (Subsingleton.elim _ _)).elim

end SarnakK.SimLift
