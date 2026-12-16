module

public import SarnakK.MarkWaveCentral
public import SarnakK.MarkWaveCentralQuotient
public import SarnakK.MarkWaveRepresented

/-!
# The central line in a product bundle

The chosen line acts in the last coordinate of the target group.
It lies in the projection kernel. When that kernel has rank one,
the entire kernel is this line.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {u r s D : ℕ}

theorem CompactGauge.one (a : CompactGauge X u) : a.size 1 = 0 := by
  obtain ⟨g,_,hg⟩ := a.lift (QuotientGroup.mk 1)
  have h := a.small g g hg hg
  rw [mul_inv_cancel,sub_self,norm_zero,mul_zero] at h
  exact le_antisymm h (a.nonneg _)

namespace GroupPath

variable (Z : GroupPath e) {b : Letter} {M : Realization b.data}
    (h : NilSize M s D) (j : Fin b.data.dim) (hj : ∀ i, i ≤ j)
local notation "Y" => GroupSignal.realization e b M
local notation "S" => Z.bundle Y b.data.dim

def line (Z : GroupPath e) {b : Letter} {M : Realization b.data}
    (h : NilSize M s D) (j : Fin b.data.dim) (hj : ∀ i, i ≤ j) :
    CentralLine (Z.bundle (GroupSignal.realization e b M) b.data.dim).Γ where
  z t := (1,(Realization.central h j hj).z t)
  zero := Prod.ext rfl (Realization.central h j hj).zero
  add t v := Prod.ext (one_mul _).symm ((Realization.central h j hj).add t v)
  central t x := Prod.ext ((one_mul _).trans (mul_one _).symm)
    ((Realization.central h j hj).central t x.2)
  integral n := ⟨Z.space.lattice.one_mem,(Realization.central h j hj).integral n⟩

theorem line_kernel (t : ℝ) : (S).φ ((Z.line h j hj).z t) = 1 := rfl

theorem line_covers (hd : b.data.dim ≤ 1) (x : Z.space.G × M.G) (hx : (S).φ x = 1) :
    ∃ t, (Z.line h j hj).z t = x := by
  refine ⟨M.law.coord x.2 j,Prod.ext hx.symm ?_⟩
  apply M.law.coord.injective
  change M.law.coord (M.law.axis j _) = _
  rw [GradedGroup.coord_axis]
  funext i
  have he : i = j := Fin.ext (by omega)
  rw [he,Pi.single_eq_same]

theorem line_length {a : SignalGauge Z.toGroupSignal u} {t v : ℕ}
    (g : NilSize M t v) (hv : v ≤ u) :
    let _ : PseudoMetricSpace (Z.space.G × (Y).space.G) :=
      (a.joint ((SignalGauge.of_size e (b := b) g).mono hv)).toGauge.metric
    (Z.line h j hj).Length D := by
  intro _ x
  let A := a.joint ((SignalGauge.of_size e (b := b) g).mono hv)
  rw [dist_comm]
  refine (A.toGauge.delta_le _ _).trans ?_
  rw [inv_one,mul_one]
  change max (a.size 1) (min 1 (b.data.L * ‖M.law.coord (M.law.axis j x)‖)) ≤ _
  rw [CompactGauge.one a.toCompactGauge,GradedGroup.coord_axis]
  refine max_le (by positivity) ((min_le_right _ _).trans ?_)
  refine mul_le_mul h.lip ?_ (norm_nonneg _) (Nat.cast_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro i
  simp only [Pi.single_apply]
  split
  · exact (Real.norm_eq_abs _).le
  simp

theorem line_quotient (hd : 0 < b.data.dim) :
    Bundle.QuotientData S ((S).reduce (Z.line h j hj) (Z.line_kernel h j hj))
      (Z.line h j hj).quotientMap :=
  (S).reduce_data _ _ hd (fun _ => (Z.space.product (Y).space).constant _)

end GroupPath
end SarnakK.PrimeTransfer.MarkWave
