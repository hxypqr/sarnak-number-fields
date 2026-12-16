module

public import SarnakK.MarkWaveCentralRank
public import SarnakK.MarkWaveRationalChart
public import SarnakK.MarkWaveLawShift

/-!
# Filtered graphs for subgroups avoiding the distinguished centre

No group laws, dimension estimate, lattice data or auxiliary metric
on the subgroup are part of this input.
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
    {S : Bundle K G B} {d k s b : ℕ} {U : Flag e S (d+1) k s}

structure SubgroupGraph (U : Flag e S (d+1) k s) (b : ℕ) where
  H : Type
  [group : Group H]
  ι : H →* G
  free : ∀ t, U.line.z t ∈ ι.range → t = 0
  a : ℕ
  r : ℕ
  Y : H ≃ (Fin a ⊕ Fin r → ℝ)
  zero : Y 1 = 0
  w : Fin a ⊕ Fin r → ℕ
  pos : ∀ i, 0 < w i
  bound : ∀ i, w i ≤ s
  order : Monotone (fun j => w (.inr j))
  forward : ∀ i, ∃ p, PolySize s b p ∧ weightedTotalDegree w p ≤ U.space.degree i ∧
    ∀ x, U.space.coord (ι x) i = p.eval₂ (algebraMap ℚ ℝ) (Y x)
  backward : ∀ j, ∃ p, PolySize s b p ∧ weightedTotalDegree U.space.degree p ≤ w j ∧
    ∀ x, Y x j = p.eval₂ (algebraMap ℚ ℝ) (U.space.coord (ι x))
  base : ∀ x y, (∀ i, Y x (.inl i) = Y y (.inl i)) → S.φ (ι x) = S.φ (ι y)
  sectionPoly : ∀ i, ∃ p, PolySize s b p ∧ ∀ x,
    Y x (.inl i) = p.eval₂ (algebraMap ℚ ℝ) (U.coord (ι x)).1

attribute [instance] SubgroupGraph.group

namespace SubgroupGraph

variable (C : SubgroupGraph U b)

theorem smaller : C.r < d+1 := by
  refine U.rank_of_line_free C.ι C.Y C.zero C.base ?_ ?_ C.free
  · intro i
    obtain ⟨p,_,_,he⟩ := C.forward i
    exact ⟨p,he⟩
  intro i
  obtain ⟨p,_,_,he⟩ := C.backward i
  exact ⟨p,he⟩

def space : PolynomialSpace e where
  G := C.H
  I := Fin C.a ⊕ Fin C.r
  coord := C.Y
  degree := C.w
  lattice := S.Γ.comap C.ι
  paths := S.paths.comap (mapPaths C.ι)
  graded f := by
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

theorem dimension (h : U.Arithmetic) : Fintype.card (Fin C.a ⊕ Fin C.r) ≤ k := by
  let F (x) := U.space.coord (C.ι (C.Y.symm x))
  choose q _ _ hq using C.backward
  let T (v : U.space.I → ℝ) (i : Fin C.a ⊕ Fin C.r) := (q i).eval₂ (algebraMap ℚ ℝ) v
  have hF : ContDiff ℝ 1 F := by
    refine contDiff_pi.mpr fun i => ?_
    obtain ⟨p,_,_,he⟩ := C.forward i
    simp only [F,he,Equiv.apply_symm_apply]
    exact contDiff_poly_eval p (fun j => contDiff_apply ℝ (fun _ => ℝ) j)
  have hT : ContDiff ℝ 1 T :=
    contDiff_pi.mpr fun i => contDiff_poly_eval (q i) (fun j => contDiff_apply ℝ (fun _ => ℝ) j)
  have he : T ∘ F = id := by
    funext v i
    simp only [Function.comp_apply,T,F,← hq,Equiv.apply_symm_apply,id_eq]
  have h₀ : F 0 = 0 := by
    unfold F
    rw [← C.zero,Equiv.symm_apply_apply,map_one,h.law.zero]
  let j : U.space.I := Sum.inr (Fin.last d)
  have hz : ∀ t : ℝ, Pi.single j t ∈ Set.range F → t = 0 := by
    rintro t ⟨x,hx⟩
    apply C.free
    refine ⟨C.Y.symm x,U.space.coord.injective ?_⟩
    change F x = U.space.coord (U.z _ t)
    rw [hx]
    funext l
    rw [Pi.single_apply]
    rcases l with l|l
    · rw [ite_eq_right (show Sum.inl l ≠ j from Sum.inl_ne_inr)]
      change 0 = (U.coord (U.z _ t)).1 l
      rw [U.entry]
      exact (congrFun h.law.zero (.inl l)).symm
    refine Eq.trans ?_ (show (U.coord (U.z (Fin.last d) t)).2 l = _ from rfl)
    rw [U.entry]
    simp only [Pi.single_apply,j]
    split_ifs with hl hh hh
    · rfl
    · exact (hh (Sum.inr.inj hl)).elim
    · exact (hl (congrArg Sum.inr hh)).elim
    · rfl
  exact (retract_rank hF hT he h₀ j hz).le.trans U.card

end SubgroupGraph
end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
