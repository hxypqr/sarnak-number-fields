module

public import SarnakK.DetectKDerivative

/-!
# Adaptation to the filtration by terminal segments of the basis
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Lifting Interpolation
open scoped Classical BigOperators commutatorElement

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M P : ℕ}

def cutoff (X : PolynomialSpace e) (d : ℕ) :=
  (Finset.univ.filter fun i => X.degree i < d).sup (fun i => (X.arrangement i).val + 1)

theorem cutoff_iff (X : PolynomialSpace e) (d : ℕ) (i : X.I) :
    X.cutoff d ≤ (X.arrangement i).val ↔ d ≤ X.degree i := by
  constructor
  · intro h
    by_contra! he
    exact Nat.not_succ_le_self _ ((Finset.le_sup (f := fun j => (X.arrangement j).val+1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i,he⟩)).trans h)
  intro h
  apply Finset.sup_le
  intro j hj
  have hd := (Finset.mem_filter.mp hj).2
  exact lt_of_not_ge fun hji => (hd.trans_le h).not_ge (order_degree hji)

def tailVectors (X : PolynomialSpace e) (d : ℕ) : Set (X.I → ℝ) :=
  (fun i => Pi.single i (1:ℝ)) '' {i | X.cutoff d ≤ (X.arrangement i).val}

theorem tail_span (X : PolynomialSpace e) (d : ℕ) (v : X.I → ℝ) :
    v ∈ Submodule.span ℝ (X.tailVectors d) ↔ starts X.degree d v := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      rintro i hi
      obtain ⟨j,hj,rfl⟩ := hx
      have hd := (X.cutoff_iff d j).mp hj
      exact Pi.single_eq_of_ne (by rintro rfl; omega) _
    | zero => intro i _; rfl
    | add x y _ _ hx hy => intro i hi; rw [Pi.add_apply,hx i hi,hy i hi,zero_add]
    | smul a x _ hx => intro i hi; rw [Pi.smul_apply,hx i hi,smul_zero]
  intro h
  have he : v = ∑ i, v i • (Pi.single i (1:ℝ) : X.I → ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : d ≤ X.degree i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,(X.cutoff_iff d i).mpr hi,rfl⟩)
  rw [h i (lt_of_not_ge hi),zero_smul]
  exact Submodule.zero_mem _

namespace CentralData

variable (A : X.CentralData s M)

theorem layer_span (d : ℕ) : Set.range (fun x : ↥(A.layer d) => A.firstKind x.val) =
    (Submodule.span ℝ (X.tailVectors d) : Set (X.I → ℝ)) := by
  ext v
  rw [SetLike.mem_coe,X.tail_span]
  constructor
  · rintro ⟨x,rfl⟩
    exact (A.adapted d _).mp x.property
  intro h
  exact ⟨⟨A.firstKind.symm v,(A.adapted d _).mpr
    (by rwa [Equiv.apply_symm_apply])⟩,A.firstKind.apply_symm_apply v⟩

theorem nesting (i j : X.I) :
    starts X.degree (X.degree i + X.degree j) (A.structureConstant i j) := by
  rw [← A.change_columns.level,show X.columns s (A.structureConstant i j) =
    X.tangent s i j from A.firstEquiv.apply_symm_apply _]
  intro k hk
  have he (n m : ℕ) : X.coord ⁅(X.generator i)^n,(X.generator j)^m⁆ k = 0 := by
    have hi : (X.generator i)^n ∈ A.layer (X.degree i) := by
      rw [← A.flow_nat]
      exact A.ray_starts _ _
    have hj : (X.generator j)^m ∈ A.layer (X.degree j) := by
      rw [← A.flow_nat]
      exact A.ray_starts _ _
    exact A.mem_layer.mp (Subgroup.commutator_le.mp (A.bracket _ _) _ hi _ hj) k hk
  simp [tangent,blend,he]

theorem line_height (hP : 1 ≤ P) :
    PlaneHeight P (Set.range fun x : ↥A.axisGroup => A.firstKind x.val) := by
  refine ⟨_,A.first_line,?_⟩
  rintro v hv i
  rw [Set.mem_singleton_iff] at hv
  rw [hv,Pi.single_apply]
  split
  · exact ⟨1,by simpa using hP,by simpa using hP,by simp⟩
  exact ⟨0,by simp,by simpa using hP,by simp⟩

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
