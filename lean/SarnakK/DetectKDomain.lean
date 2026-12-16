module

public import SarnakK.DetectKLie

/-!
# Compact fundamental set from the ordered integral generators
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting Topology
open scoped Classical BigOperators Manifold ContDiff

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}

namespace CentralData

variable {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M) (hg : X.ExactGrid)

include A hg in
theorem lattice_adjust (x : X.G) (n : ℕ) (hn : n ≤ Fintype.card X.I) :
    ∃ z ∈ X.lattice, ∀ i, (X.arrangement i).val < n →
      X.coord (x*z) i ∈ Set.Ico (0:ℝ) 1 := by
  induction n with
  | zero => exact ⟨1,X.lattice.one_mem,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨z,hz,h⟩ := ih (by omega)
    let j := X.arrangement.symm ⟨n,hn⟩
    have hj : (X.arrangement j).val = n := by simp [j]
    let a : ℤ := ⌊X.coord (x*z) j⌋
    refine ⟨z*A.ray j (-a:ℤ),X.lattice.mul_mem hz (A.ray_int hg j _),?_⟩
    intro i hi
    have hij : X.arrangement i ≤ X.arrangement j := by
      rw [Fin.le_def,hj]
      omega
    rw [← mul_assoc,A.ray_step (x*z) hij]
    by_cases he : i = j
    · rw [he,Pi.single_eq_same,Int.cast_neg,← sub_eq_add_neg]
      exact ⟨sub_nonneg.mpr (Int.floor_le _),sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    rw [Pi.single_eq_of_ne he,add_zero]
    exact h i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun heq =>
      he (X.arrangement.injective (Fin.ext (heq.trans hj.symm)))))

include A hg in
theorem lattice_domain (x : X.G) : ∃ z ∈ X.lattice, X.coord (x*z) ∈ Set.Icc 0 1 := by
  obtain ⟨z,hz,h⟩ := A.lattice_adjust hg x _ le_rfl
  exact ⟨z,hz,fun i => (h i (X.arrangement i).isLt).1,
    fun i => (h i (X.arrangement i).isLt).2.le⟩

include A hg in
theorem compact_quotient : letI := X.euclidean; CompactSpace (X.G ⧸ X.lattice) := by
  let _ := X.euclidean
  let f (v : X.I → ℝ) : X.G ⧸ X.lattice := X.coord.symm v
  have hf : Continuous f := QuotientGroup.continuous_mk.comp X.coordHomeo.symm.continuous
  have he : f '' Set.Icc 0 1 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨z,hz,hxz⟩ := A.lattice_domain hg x
    refine ⟨_,hxz,?_⟩
    unfold f
    rw [Equiv.symm_apply_apply,QuotientGroup.mk_mul_of_mem _ hz]
  exact ⟨he ▸ (isCompact_Icc.image hf)⟩

include A hg in
theorem discrete_lattice : letI := X.euclidean; DiscreteTopology ↥X.lattice := by
  let _ := X.euclidean
  let _ := A.group_topology
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have hc : Continuous (fun x : ↥X.lattice => ‖X.coord x.val‖) :=
    (X.coordHomeo.continuous.comp continuous_subtype_val).norm
  have he : {x : ↥X.lattice | ‖X.coord x.val‖ < 1} = {1} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff]
    constructor
    · intro hx
      apply Subtype.ext
      apply X.coord.injective
      change X.coord x.val = X.coord 1
      rw [A.law.zero]
      funext i
      obtain ⟨n,hn⟩ := (hg _).mp x.property i
      have h := (norm_le_pi_norm _ i).trans_lt hx
      rw [hn,Real.norm_eq_abs,← Int.cast_abs] at h
      have h' : |n| < 1 := by exact_mod_cast h
      rw [abs_lt] at h'
      have hn' : n = 0 := by omega
      rw [hn,hn',Int.cast_zero,Pi.zero_apply]
    rintro rfl
    change ‖X.coord 1‖ < 1
    rw [A.law.zero,norm_zero]
    exact zero_lt_one
  rw [← he]
  exact isOpen_lt hc continuous_const

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
