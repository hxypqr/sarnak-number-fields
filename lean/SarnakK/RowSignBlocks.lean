module

public import SarnakK.RowSignPowers

/-!
# Assembling all positive degrees with zero constant term
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {d : ℕ} {σ R : Type} [Fintype σ] [CommRing R]

abbrev Blocks (σ R : Type) (d : ℕ) := ∀ j : Fin d, Powers σ (j.val+1) → R

def blocks (d : ℕ) (p : MvPolynomial σ R) : Blocks σ R d :=
  fun j => block (j.val+1) p

def combine (v : Blocks σ R d) : MvPolynomial σ R :=
  ∑ j, assemble (v j)

theorem combine_degree (v : Blocks σ R d) : (combine v).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro j _
  exact (assemble_homogeneous _).totalDegree_le.trans j.isLt

theorem combine_zero (v : Blocks σ R d) : (combine v).coeff 0 = 0 := by
  rw [combine,coeff_sum]
  exact Finset.sum_eq_zero fun j _ => (assemble_homogeneous _).coeff_eq_zero (by simp)

theorem blocks_combine (v : Blocks σ R d) : blocks d (combine v) = v := by
  funext j i
  rw [blocks,block,combine,coeff_sum,Finset.sum_eq_single j]
  · exact congrFun (block_assemble (v j)) i
  · intro l _ hl
    refine (assemble_homogeneous _).coeff_eq_zero ?_
    rw [i.property]
    exact fun h => hl (Fin.ext (Nat.succ.inj h.symm))
  simp

omit [Fintype σ] in
theorem blocks_ext {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h₀ : p.coeff 0 = q.coeff 0) (hb : blocks d p = blocks d q) : p = q := by
  apply MvPolynomial.ext
  intro m
  by_cases hm : m.degree = 0
  · rwa [(Finsupp.degree_eq_zero_iff m).mp hm]
  by_cases hl : m.degree ≤ d
  · exact congrFun (congrFun hb ⟨m.degree-1,by omega⟩) ⟨m,by dsimp only; omega⟩
  rw [coeff_eq_zero_of_totalDegree_lt (hp.trans_lt (lt_of_not_ge hl)),
    coeff_eq_zero_of_totalDegree_lt (hq.trans_lt (lt_of_not_ge hl))]

omit [Fintype σ] in
theorem blocks_C (d : ℕ) (c : R) : blocks (σ := σ) d (C c) = 0 := by
  funext j m
  exact coeff_eq_zero_of_totalDegree_lt
    ((totalDegree_C _).trans_lt (by change 0 < m.val.degree; rw [m.property]; omega))

omit [Fintype σ] in
theorem blocks_add (d : ℕ) (p q : MvPolynomial σ R) :
    blocks d (p+q) = blocks d p + blocks d q := by
  funext j i
  rfl

omit [Fintype σ] in
theorem blocks_sub (d : ℕ) (p q : MvPolynomial σ R) :
    blocks d (p-q) = blocks d p - blocks d q := by
  funext j i
  rfl

theorem combine_blocks {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    C (p.coeff 0) + combine (blocks d p) = p := by
  apply blocks_ext _ hp
  · rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,combine_zero,add_zero,coeff_zero_C]
  · rw [blocks_add,blocks_C,zero_add,blocks_combine]
  exact (totalDegree_add _ _).trans
    (max_le (by rw [totalDegree_C]; exact Nat.zero_le _) (combine_degree _))

end SarnakK.SimLift
