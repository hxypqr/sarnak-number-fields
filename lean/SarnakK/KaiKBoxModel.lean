module

public import SarnakK.KaiKBoxWindow

/-!
# Vertex models on the fixed endpoint set of a network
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

open SimLift MixedCentral Overlap Flatten

variable {Z T S : Finset (𝓞 K)} {E : Arcs Z T} {η : ℝ}

omit [NumberField K] in
/-- Restrict to the vertices for which the network degree bound was
proved. The outgoing rows are unchanged by this second restriction. -/
theorem network_endpoints (h : Network E S η) :
    ∃ F ⊆ E, Network F S η ∧ Ends F (fun z => z.val ∈ S) := by
  let F := induced E (fun a => a.1.val) S
  have hs : F ⊆ E := Finset.filter_subset _ _
  have ho (x : G) :
      outgoing F (fun a => a.1.val) S x = outgoing E (fun a => a.1.val) S x := by
    ext a
    simp only [outgoing, F, induced, Finset.mem_filter]
    tauto
  refine ⟨F,hs,⟨h.prime,h.injective,?_,?_,?_,h.subset,h.nonempty,h.pos,?_⟩,?_⟩
  · exact fun a b c hab hac => h.unique a b c (hs hab) (hs hac)
  · intro a b hab
    obtain ⟨he,ha,hb⟩ := Finset.mem_filter.mp hab
    exact Finset.mem_filter.mpr ⟨h.symmetric _ _ he,hb,ha⟩
  · exact fun a b hab => h.distinct a b (hs hab)
  · intro x hx
    rw [ho]
    exact h.degree x hx
  · exact fun a ha => (Finset.mem_filter.mp ha).2

/-- The vertex family is specified only on the original graph. Outside
it we use zero, with no new assumptions on the ambient lattice. -/
def vertexStage (e : Coordinates K) {r : ℕ} (L : SkewLaw r)
    (s v : ℕ) (hv : 0 < v) (f : ↥Z → V → (Fin r → ℝ) × ℝ) : Stage e r where
  law := L
  h := v
  pos := Nat.cast_pos.mpr hv
  d := s
  M := 1
  nonzero := one_ne_zero
  g z := if hz : z ∈ Z then f ⟨z,hz⟩ else 0

theorem vertexStage_site (e : Coordinates K) {r : ℕ} (L : SkewLaw r)
    (s v : ℕ) (hv : 0 < v) (f : ↥Z → V → (Fin r → ℝ) × ℝ) (z : ↥Z) :
    (vertexStage e L s v hv f).g z.val = f z := by
  simp only [vertexStage,dite_eq_left z.property]

/-- Finite families admit a common horizontal coefficient bound, with no
quantitative claim before reducing coefficients modulo the lattice. -/
theorem model_of_polyPair {e : Coordinates K} {r : ℕ} {A : Stage e r}
    (h : ∀ x ∈ S, PolyPair A.d (A.g x)) :
    ∃ z H, Model A S z H := by
  have hv : ∀ x ∈ S, ∀ i : Fin r, ∃ P : MvPolynomial J ℝ, P.totalDegree ≤ A.d ∧
      ∀ t, (A.g x t).1 i = eval t P := fun x hx => (h x hx).1
  have hc : ∀ x ∈ S, ∃ P : MvPolynomial J ℝ, P.totalDegree ≤ A.d ∧
      ∀ t, (A.g x t).2 = eval t P := fun x hx => (h x hx).2
  choose! z hz he using hc
  choose! P hP hp using hv
  let B (x : G) (i : Fin r) := ∑ m ∈ (P x i).support, |(P x i).coeff m|
  have hB (x i) : 0 ≤ B x i := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let H := ∑ x ∈ S, ∑ i, B x i
  have hn (x) : 0 ≤ ∑ i, B x i := Finset.sum_nonneg (fun i _ => hB x i)
  have hH : 0 ≤ H := Finset.sum_nonneg (fun x _ => hn x)
  refine ⟨z,H,hH,fun x hx => ⟨hz x hx,he x hx⟩,?_⟩
  intro x hx i
  refine ⟨P x i,hP x hx i,?_,hp x hx i⟩
  intro m
  by_cases hm : m ∈ (P x i).support
  · have h₁ : |(P x i).coeff m| ≤ B x i :=
      Finset.single_le_sum (f := fun m => |(P x i).coeff m|) (fun _ _ => abs_nonneg _) hm
    have h₂ : B x i ≤ ∑ j, B x j :=
      Finset.single_le_sum (fun j _ => hB x j) (Finset.mem_univ i)
    exact (h₁.trans h₂).trans (Finset.single_le_sum (fun y _ => hn y) hx)
  · rw [notMem_support_iff.mp hm,abs_zero]
    exact hH

end SarnakK.PrimeTransfer.MarkGraph
