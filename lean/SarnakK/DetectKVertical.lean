module

public import SarnakK.DetectKPaths

/-!
# Height of the central frequency in the quotient distance

For a central coordinate line in an exact grid, the marked coordinate
of a translated lattice element is the line parameter plus an integer.
Thus the intrinsic circle distance can be recovered from any pair of
representatives of the two orbit points.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Lifting AddCircle
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M r : ℕ} (A : X.CentralData s M)

namespace CentralData

theorem axis_starts (t : ℝ) : starts X.degree (X.degree A.j) (X.coord (A.Z.z t)) := by
  intro i hi
  rw [A.axis,ite_eq_right (show i ≠ A.j by rintro rfl; exact lt_irrefl _ hi)]

theorem axis_add (t : ℝ) (x : X.G) : X.coord (A.Z.z t*x) A.j = t + X.coord x A.j := by
  have hx : starts X.degree 1 (X.coord x) := A.mem_layer.mp (by rw [A.layer_one]; exact Subgroup.mem_top _)
  rw [A.product_add (A.axis_starts t) hx A.j (Nat.lt_succ_self _),A.axis,ite_eq_left rfl]

theorem orbit_period (hg : X.ExactGrid) (t : ℝ) :
    A.Z.z t ∈ X.lattice ↔ ∃ n : ℤ, t = n := by
  constructor
  · intro ht
    simpa [A.axis] using (hg _).mp ht A.j
  rintro ⟨n,rfl⟩
  exact A.Z.integral _

theorem axis_bound (hg : X.ExactGrid) (t : ℝ) (z : X.G) (hz : z ∈ X.lattice) :
    ‖(t : 𝕋)‖ ≤ min 1 ‖X.coord (A.Z.z t*z)‖ := by
  obtain ⟨a,ha,he,hb⟩ := Vertical.circle_representative (t : 𝕋)
  refine le_min (he ▸ (hb.trans (by norm_num : (1:ℝ)/2 ≤ 1))) ?_
  refine le_trans ?_ (norm_le_pi_norm _ A.j)
  obtain ⟨n,hn⟩ := (hg _).mp hz A.j
  rw [A.axis_add,hn,Real.norm_eq_abs]
  by_cases ht : |t+n| ≤ 1/2
  · have hz' : ((n:ℝ) : 𝕋) = 0 := (coe_eq_zero_iff _).mpr ⟨n,by rw [zsmul_eq_mul,mul_one]⟩
    have h := (norm_coe_eq_abs_iff (x := t+n) _ one_ne_zero).mpr (by rwa [abs_one])
    rw [coe_add,hz',add_zero] at h
    exact h.le
  exact he ▸ (hb.trans (not_le.mp ht).le)

theorem axis_sub (t u : ℝ) (z w : X.G) :
    (A.Z.z t*z)*(A.Z.z u*w)⁻¹ = A.Z.z (t-u)*(z*w⁻¹) := by
  have hn : A.Z.z (-u) = (A.Z.z u)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← A.Z.add,add_neg_cancel,A.Z.zero]
  rw [sub_eq_add_neg,A.Z.add,hn,mul_inv_rev]
  have hc := A.Z.central u (z*w⁻¹)
  have hc' : Commute (A.Z.z u) (z*w⁻¹) := hc
  rw [mul_assoc,mul_assoc,← mul_assoc z,← hc'.inv_left.eq]

theorem axis_lower (hg : X.ExactGrid) (hr : Fintype.card X.I ≤ r) (t u : ℝ) :
    ‖((t-u:ℝ) : 𝕋)‖ ≤ (conjugateCost r s M:ℝ) * X.cosetLength (A.Z.z t) (A.Z.z u) := by
  have hc : (0:ℝ) < conjugateCost r s M := Nat.cast_pos.mpr (conjugateCost_pos _ _ _)
  rw [mul_comm,← div_le_iff₀ hc]
  refine le_csInf ⟨_,A.Z.z t,A.Z.z u,rfl,rfl,rfl⟩ ?_
  rintro _ ⟨x,y,hx,hy,rfl⟩
  have hx' := QuotientGroup.eq.mp hx.symm
  have hy' := QuotientGroup.eq.mp hy.symm
  rw [div_le_iff₀ hc,mul_comm]
  refine le_trans ?_ (coord_le_length A hr x y)
  have h := A.axis_bound hg (t-u) _ (X.lattice.mul_mem hx' (X.lattice.inv_mem hy'))
  rwa [← A.axis_sub,mul_inv_cancel_left,mul_inv_cancel_left] at h

def VerticalHeight (m : ℤ) (B : ℕ) : Prop :=
  ∀ t u : ℝ, ‖m • ((t-u:ℝ) : 𝕋)‖ ≤ (B:ℝ) * X.cosetLength (A.Z.z t) (A.Z.z u)

theorem vertical (hg : X.ExactGrid) (hr : Fintype.card X.I ≤ r)
    {m : ℤ} (hm : |m| ≤ (M:ℤ)) : A.VerticalHeight m (M * conjugateCost r s M) := by
  intro t u
  rw [Nat.cast_mul,mul_assoc]
  refine (norm_zsmul_le _ _).trans ?_
  exact mul_le_mul (by rw [Int.norm_eq_abs]; exact_mod_cast hm) (A.axis_lower hg hr t u)
    (norm_nonneg _) (Nat.cast_nonneg _)

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
