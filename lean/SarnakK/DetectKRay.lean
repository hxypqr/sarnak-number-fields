module

public import SarnakK.DetectKAdapted

/-!
# Compatibility of first- and second-kind charts

In first-kind coordinates, each of the real one-parameter subgroups
used to construct the ordered product is literally a coordinate ray.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Lifting Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)

theorem flow_pow (x : X.G) (t : ℝ) (n : ℕ) :
    (A.flow x t)^n = A.flow x ((n:ℝ)*t) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul,A.flow_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,A.flow_add]

theorem lie_flow (x : X.G) (t : ℝ) :
    X.lieCoord s (A.flow x t) = t • X.lieCoord s x := by
  funext i
  have he (n : ℕ) : X.coord ((A.flow x t)^n) i =
      (A.powerPoly x i).eval ((n:ℝ)*t) := by rw [A.flow_pow,A.flow_coord]
  rw [Pi.smul_apply,smul_eq_mul,A.log_flow x,lieCoord,funext he,
    blend_scale ((A.power_degree x i).trans (A.bound i)),pow_one,mul_comm]

theorem first_flow (x : X.G) (t : ℝ) :
    A.firstKind (A.flow x t) = t • A.firstKind x := by
  apply A.firstEquiv.injective
  change X.columns s _ = X.columns s _
  rw [map_smul,A.columns_first,A.columns_first,A.lie_flow]

theorem first_ray (i : X.I) (t : ℝ) : A.firstKind (A.ray i t) = Pi.single i t := by
  apply A.firstEquiv.injective
  change X.columns s _ = X.columns s _
  rw [A.columns_first,ray,A.lie_flow]
  funext j
  rw [Pi.smul_apply,smul_eq_mul,columns_apply,Finset.sum_eq_single i,Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk,zero_mul]
  exact fun hi => (hi (Finset.mem_univ i)).elim

theorem first_axis (t : ℝ) : A.firstKind (A.Z.z t) = Pi.single A.j t := by
  rw [← A.ray_axis,A.first_ray]

theorem first_line : Set.range (fun x : ↥A.axisGroup => A.firstKind x.val) =
    (Submodule.span ℝ ({Pi.single A.j (1:ℝ)} : Set (X.I → ℝ)) : Set (X.I → ℝ)) := by
  ext v
  have he (t : ℝ) : t • (Pi.single A.j (1:ℝ) : X.I → ℝ) = Pi.single A.j t := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,Pi.single_apply,Pi.single_apply]
    split <;> simp
  rw [SetLike.mem_coe,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨x,t,rfl⟩,rfl⟩
    exact ⟨t,(he t).trans (A.first_axis t).symm⟩
  rintro ⟨t,rfl⟩
  exact ⟨⟨A.Z.z t,t,rfl⟩,(A.first_axis t).trans (he t).symm⟩

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
