module

public import SarnakK.MarkWaveCentral

/-!
# Reducing arbitrary paths by integral polynomial right translations
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev ColourMatrix

variable {e : Coordinates K} {p : Presentation} {M : Realization p} {s r D h : ℕ}

theorem raise_reduced {f : 𝓞 K → ℝ} (hf : (Terms.monomials e s).Reduced f)
    (h : s ≤ D) : (Terms.monomials e D).Reduced f := by
  induction h with
  | refl => exact hf
  | @step d _ ih =>
    obtain ⟨a,ha,rfl⟩ := ih
    let b (j : (Terms.monomials e d).index × Option (Fin dK)) :=
      if j.2 = none then a j.1 else 0
    refine ⟨b,?_,?_⟩
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      rintro ⟨j,_|k⟩
      · exact (norm_le_pi_norm a j).trans ha
      simp [b]
    funext x
    simp [Terms.eval,Terms.monomials,Terms.powers,Terms.product,Terms.affineTerms,
      Fintype.sum_prod_type,b]

theorem axis_mem (hm : NilSize M s D) (j : Fin p.dim) (z : ℤ) :
    M.law.axis j z ∈ M.lattice := by
  rw [hm.integral,M.law.coord_axis]
  intro i
  by_cases he : i = j
  · exact ⟨z,by simp [he]⟩
  exact ⟨0,by simp [Pi.single_eq_of_ne he]⟩

theorem axis_mul (hm : NilSize M s D) (x : M.G) (t : ℝ)
    {i j : Fin p.dim} (hi : i ≤ j) :
    M.law.coord (x * M.law.axis j t) i = M.law.coord x i + (Pi.single j t : Space p.dim) i := by
  refine (M.law.mul_coordinate hm.identity (.inr ?_)).trans ?_
  · intro k hk
    by_cases he : k = j
    · subst k; exact hm.sorted hi
    exact (hk (by rw [M.law.coord_axis,Pi.single_eq_of_ne he])).elim
  rw [M.law.coord_axis]

theorem axis_path {m : 𝓞 K → ℤ} {i : Fin p.dim}
    (hm : (Terms.monomials e (M.law.profile s i)).Spans (fun x => (m x:ℝ))) :
    (fun x => M.law.axis i (m x)) ∈ M.law.paths e s := by
  intro j
  simp only [Function.comp_apply,M.law.coord_axis]
  by_cases he : j = i
  · subst j
    simpa only [Pi.single_eq_same] using hm
  simp only [Pi.single_eq_of_ne he]
  exact Terms.monomial_constant e _ _

set_option maxHeartbeats 1000000 in
theorem bounded_path (hm : NilSize M s D) {g : 𝓞 K → Space p.dim}
    (hg : LatticeTrajectory e s g) :
    ∃ y : 𝓞 K → Space p.dim,
      (∀ i, (Terms.monomials e (s*s)).Reduced (fun x => y x i)) ∧
      ∀ {F}, p.chart.Observable p.L F → ∀ x, F (y x) = F (g x) := by
  have h (n : ℕ) (hn : n ≤ p.dim) :
      ∃ y ∈ M.law.paths e s, (∀ i : Fin p.dim, i.val < n →
        (Terms.monomials e (s*s)).Reduced (fun x => M.law.coord (y x) i)) ∧
      ∀ {F}, p.chart.Observable p.L F → ∀ x, F (M.law.coord (y x)) = F (g x) := by
    induction n with
    | zero =>
      refine ⟨M.law.coord.symm ∘ g,M.law.from_coords (fun i =>
        (hg i).raise (M.law.ge_degree _ _)),fun i h => (Nat.not_lt_zero _ h).elim,?_⟩
      intro F _ x
      simp
    | succ n ih =>
      obtain ⟨y,hy,hr,hF⟩ := ih (Nat.le_of_succ_le hn)
      let j : Fin p.dim := ⟨n,hn⟩
      have hj : (Terms.monomials e (M.law.profile s j)).Spans
          (fun x => M.law.coord (y x) j) := hy j
      obtain ⟨m,hpath,hred⟩ := hj.reduce
      let z := fun x => M.law.axis j (m x)
      have hz : z ∈ M.law.paths e s := axis_path hpath
      refine ⟨y*z,(M.law.paths e s).mul_mem hy hz,?_,?_⟩
      · intro i hi
        have he : (fun x => M.law.coord ((y*z) x) i) =
            fun x => M.law.coord (y x) i + (Pi.single j (m x:ℝ) : Space p.dim) i :=
          funext fun x => axis_mul hm _ _ (Nat.le_of_lt_succ hi : i ≤ j)
        rw [he]
        have hij' : i ≤ j := Nat.le_of_lt_succ hi
        rcases lt_or_eq_of_le hij' with hlt|hij
        · simpa only [Pi.single_eq_of_ne hlt.ne,add_zero] using hr i hlt
        subst i
        simp only [Pi.single_eq_same]
        exact raise_reduced hred (Nat.mul_le_mul_left s (hm.weight j))
      intro F hf x
      exact (M.invariant hf (axis_mem hm j (m x)) (y x)).trans (hF hf x)
  obtain ⟨y,_,hy,hF⟩ := h p.dim le_rfl
  exact ⟨M.law.coord ∘ y,fun i => hy i i.isLt,hF⟩

end SarnakK.PrimeTransfer.MarkGraph
