module

public import SarnakK.MarkWaveCentralPair
public import SarnakK.MarkWaveCentral
public import SarnakK.MarkWaveSection

/-!
# Uniform polynomial trajectories and central data for a fixed integral model
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev Lifting OrdinaryLaw MvPolynomial
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D : ℕ} {j : Fin p.dim}
local notation "dK" => Module.finrank ℚ K

def space (e : Coordinates K) (M : Realization p) (s : ℕ) : PolynomialSpace e where
  G := M.G
  I := Fin p.dim
  coord := M.law.coord
  degree := M.law.profile s
  lattice := M.lattice
  paths := M.law.paths e s
  graded _ := M.law.mem_paths

theorem degree_pos (h : NilSize M s D) (j : Fin p.dim) : 0 < s :=
  (M.law.positive j).trans_le (h.weight j)

theorem bound_pos (h : NilSize M s D) (j : Fin p.dim) : 0 < D :=
  ((M.law.invPoly j).coeff 0).den_pos.trans_le ((h.inv j).den 0)

def data (e : Coordinates K) (h : NilSize M s D) (j : Fin p.dim) (hj : ∀ i, i ≤ j) :
    (space e M s).CentralData (s*s) D where
  positive i := Nat.mul_pos (degree_pos h j) (M.law.positive i)
  bound i := Nat.mul_le_mul_left s (h.weight i)
  law := (CoordinateLaws.realized h).mono (Nat.le_mul_of_pos_right s (degree_pos h j)) le_rfl
  lattice := by
    refine ⟨1,bound_pos h j,Nat.one_pos,⟨?_,?_⟩⟩
    · intro x hx i
      rw [Nat.cast_one,one_mul]
      exact (h.integral x).mp hx i
    intro x hx
    apply (h.integral x).mpr
    simp only [Nat.cast_one,one_mul] at hx
    exact hx
  Z := Realization.central h j hj
  j := j
  axis t i := by
    change M.law.coord (M.law.axis j t) i = _
    rw [GradedGroup.coord_axis,Pi.single_apply]
    split_ifs <;> simp_all

def orbit (e : Coordinates K) (M : Realization p)
    (g : Fin p.dim → MvPolynomial (Fin dK) ℝ) (t : 𝓞 K) :=
  M.law.coord.symm (coords g (rawTime e t))

theorem orbit_mem {g : Fin p.dim → MvPolynomial (Fin dK) ℝ}
    (hg : ∀ i, (g i).totalDegree ≤ s) : orbit e M g ∈ M.law.paths e s := by
  apply M.law.of_uniform
  intro i
  have hw : weightedTotalDegree (fun _ : Fin dK => 1) (g i) ≤ s := by
    refine Finset.sup_le fun m hm => ?_
    simpa only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,mul_one,id_eq]
      using (le_totalDegree hm).trans (hg i)
  have h₁ (l : Fin dK) : (Terms.monomials e (1*1)).Spans (fun v => rawTime e v l) := by
    change (Terms.monomials e (1*1)).Spans (fun v => (e v l:ℝ))
    simpa only [Terms.monomials,Terms.powers,Terms.product,Terms.constant,Terms.affineTerms,
      one_mul] using (Terms.monomials e 1).term_value ((),some l)
  simp only [Function.comp_apply,orbit,Equiv.apply_symm_apply,coords]
  have ht := graded_eval₂ (RingHom.id ℝ) (d := 1) hw (x := rawTime e) h₁
  rw [one_mul] at ht
  exact ht

end SarnakK.PrimeTransfer.MarkWave.NilPair
