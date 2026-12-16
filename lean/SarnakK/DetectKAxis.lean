module

public import SarnakK.DetectKVertical
public import SarnakK.DetectKCriterion

/-!
# The marked line is a rational one-dimensional central subgroup
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Lifting Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)

def axisGroup : Subgroup X.G where
  carrier := Set.range A.Z.z
  one_mem' := ⟨0,A.Z.zero⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u+v,A.Z.add _ _⟩
  inv_mem' := by
    rintro _ ⟨u,rfl⟩
    exact ⟨-u,eq_inv_of_mul_eq_one_right (by rw [← A.Z.add,add_neg_cancel,A.Z.zero])⟩

theorem axis_central : A.axisGroup ≤ Subgroup.center X.G := by
  rintro _ ⟨u,rfl⟩
  exact Subgroup.mem_center_iff.mpr (fun x => (A.Z.central u x).symm)

theorem axis_inj : Function.Injective A.Z.z := by
  intro t u he
  simpa [A.axis] using congrArg (fun x => X.coord x A.j) he

theorem axis_power (t : ℝ) (n : ℕ) : (A.Z.z t)^n = A.Z.z (t*n) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,mul_zero,A.Z.zero]
  | succ n ih => rw [pow_succ,ih,← A.Z.add,Nat.cast_succ,mul_add,mul_one]

theorem log_axis (t : ℝ) :
    X.lieCoord s (A.Z.z t) = t • (Pi.single A.j (1:ℝ) : X.I → ℝ) := by
  have hs : 1 ≤ s := (A.positive A.j).trans_le (A.bound _)
  funext i
  let c := if i = A.j then t else 0
  have he (n : ℕ) : X.coord ((A.Z.z t)^n) i = c*(n:ℝ)^1 := by
    rw [A.axis_power,A.axis,pow_one]
    unfold c
    split <;> simp
  rw [lieCoord,show (fun n : ℕ => X.coord ((A.Z.z t)^n) i) =
    (fun n : ℕ => c*(n:ℝ)^1) from funext he,blend_moment hs,ite_eq_left rfl,
    Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  unfold c
  split <;> simp

theorem log_axis_range :
    Set.range (fun x : ↥A.axisGroup => X.lieCoord s x.val) =
      (Submodule.span ℝ ({Pi.single A.j (1:ℝ)} : Set (X.I → ℝ)) : Set (X.I → ℝ)) := by
  ext v
  constructor
  · rintro ⟨⟨x,t,rfl⟩,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨t,(A.log_axis t).symm⟩
  intro hv
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨⟨A.Z.z t,t,rfl⟩,A.log_axis t⟩

theorem axis_height :
    PlaneHeight 1 (Set.range fun x : ↥A.axisGroup => X.lieCoord s x.val) := by
  refine ⟨_,A.log_axis_range,?_⟩
  intro v hv i
  obtain rfl := Set.mem_singleton_iff.mp hv
  rw [Pi.single_apply]
  split
  · exact ⟨1,by norm_num,by norm_num,by norm_num⟩
  exact ⟨0,by norm_num,by norm_num,by norm_num⟩

theorem axis_trivial {H : Subgroup X.G} (h : H ⊓ A.axisGroup = ⊥) :
    ∀ t, A.Z.z t ∈ H → t = 0 := by
  intro t ht
  have hm : A.Z.z t ∈ H ⊓ A.axisGroup := ⟨ht,t,rfl⟩
  rw [h,Subgroup.mem_bot] at hm
  exact A.axis_inj (hm.trans A.Z.zero.symm)

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
