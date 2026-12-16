module

public import SarnakK.MarkWaveOrderedLaw
public import SarnakK.MarkWaveSubgroupCode

/-!
# Algebraic charts of proper rational subgroups

A chart describes an embedded group by an adapted list of real
coordinates. Its maps are rational polynomials in both directions.
All path, metric and lattice requirements will be derived in these
coordinates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open MvPolynomial NumberField Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s b : ℕ} {U : Flag e S d k s}

structure RationalChart (U : Flag e S d k s) (b : ℕ) where
  H : Type
  [group : Group H]
  ι : H →* G
  a : ℕ
  r : ℕ
  smaller : r < d
  dim : a+r ≤ b
  large : k ≤ b
  Y : H ≃ (Fin a ⊕ Fin r → ℝ)
  w : Fin a ⊕ Fin r → ℕ
  pos : ∀ i, 0 < w i
  bound : ∀ i, w i ≤ s
  order : Monotone (fun j => w (.inr j))
  law : CoordinateLaws s b Y
  forward : ∀ i, ∃ p, PolySize s b p ∧ weightedTotalDegree w p ≤ U.space.degree i ∧
    ∀ x, U.space.coord (ι x) i = p.eval₂ (algebraMap ℚ ℝ) (Y x)
  backward : ∀ j, ∃ p, PolySize s b p ∧ weightedTotalDegree U.space.degree p ≤ w j ∧
    ∀ x, Y x j = p.eval₂ (algebraMap ℚ ℝ) (U.space.coord (ι x))
  base : ∀ x y, (∀ i, Y x (.inl i) = Y y (.inl i)) → S.φ (ι x) = S.φ (ι y)
  sectionPoly : ∀ i, ∃ p, PolySize s b p ∧ ∀ x,
    Y x (.inl i) = p.eval₂ (algebraMap ℚ ℝ) (U.coord (ι x)).1

attribute [instance] RationalChart.group

namespace RationalChart

variable (C : RationalChart U b)

theorem injective : Function.Injective C.ι := by
  intro x y h
  apply C.Y.injective
  funext j
  obtain ⟨p,_,_,he⟩ := C.backward j
  rw [he,he,h]

theorem base_iff (x y : C.H) : S.φ (C.ι x) = S.φ (C.ι y) ↔
    ∀ i, C.Y x (.inl i) = C.Y y (.inl i) := by
  refine ⟨?_,C.base _ _⟩
  intro h i
  obtain ⟨p,_,he⟩ := C.sectionPoly i
  rw [he,he,(U.projection _ _).mp h]

def paths : Subgroup (𝓞 K → C.H) := S.paths.comap (mapPaths C.ι)

theorem graded (f : 𝓞 K → C.H) : f ∈ C.paths ↔
    ∀ i, (Terms.monomials e (C.w i)).Spans (fun v => C.Y (f v) i) := by
  change C.ι ∘ f ∈ U.space.paths ↔ _
  rw [U.space.graded]
  constructor
  · intro hx j
    obtain ⟨p,_,hd,he⟩ := C.backward j
    simp only [he]
    simpa only [one_mul] using graded_eval₂ (algebraMap ℚ ℝ) (d := 1) hd
      (x := fun v => U.space.coord (C.ι (f v))) (by simpa only [one_mul,Function.comp_apply] using hx)
  intro hx i
  obtain ⟨p,_,hd,he⟩ := C.forward i
  simp only [Function.comp_apply,he]
  simpa only [one_mul] using graded_eval₂ (algebraMap ℚ ℝ) (d := 1) hd
    (x := fun v => C.Y (f v)) (by simpa only [one_mul] using hx)

def lattice : Subgroup C.H := S.Γ.comap C.ι

def space : PolynomialSpace e where
  G := C.H
  I := Fin C.a ⊕ Fin C.r
  coord := C.Y
  degree := C.w
  lattice := C.lattice
  paths := C.paths
  graded := C.graded

def bundle : Bundle K C.H B where
  Γ := C.lattice
  φ := S.φ.comp C.ι
  paths := C.paths
  base := 1
  rank := C.r

theorem inclusion : Inclusion C.bundle S C.ι := ⟨fun _ => rfl,fun _ h => h⟩

def triangular : Triangular C.Y := C.space.triangular C.law C.pos

theorem card : Fintype.card (Fin C.a ⊕ Fin C.r) ≤ b := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  exact C.dim

end RationalChart
end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
