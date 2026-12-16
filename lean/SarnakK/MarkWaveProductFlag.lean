module

public import SarnakK.MarkWaveProductLine
public import SarnakK.MarkWaveFlag

/-!
# The flag on a product of a witness path and a nilpotent target
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {Z : GroupPath e} {u r s k D : ℕ} {b : Letter} {M : Realization b.data}

theorem axis_action (h : NilSize M s D) {i j : Fin b.data.dim} (hj : j ≤ i) (x : M.G) (t : ℝ) :
    M.law.coord (x*M.law.axis i t) j =
      M.law.coord x j + (Pi.single i t : Space b.data.dim) j ∧
    M.law.coord (M.law.axis i t*x) j =
      M.law.coord x j + (Pi.single i t : Space b.data.dim) j := by
  have ha : ∀ l, M.law.coord (M.law.axis i t) l ≠ 0 → M.law.weight j ≤ M.law.weight l := by
    intro l hl
    by_cases he : l = i
    · exact he.symm ▸ h.sorted hj
    exact (hl (by rw [GradedGroup.coord_axis,Pi.single_eq_of_ne he])).elim
  rw [M.law.mul_coordinate h.identity (.inr ha),M.law.mul_coordinate h.identity (.inl ha),
    GradedGroup.coord_axis,add_comm _ (M.law.coord x j)]
  exact ⟨rfl,rfl⟩

namespace SignalGauge

local notation "Y" => GroupSignal.realization e b M

def productFlag (a : SignalGauge Z.toGroupSignal k)
    (g : NilSize M u D) (hD : D ≤ k)
    (h : NilSize M s k) (hd : b.data.degree ≤ s)
    (hZ : ∀ i, Z.space.degree i ≤ s^2)
    (hn : Fintype.card Z.space.I + b.data.dim ≤ k) :
    let _ : PseudoMetricSpace (Z.space.G × (Y).space.G) :=
      (a.joint ((of_size e (b := b) g).mono hD)).toGauge.metric
    Bundle.Flag e (Z.bundle Y b.data.dim) b.data.dim k (s^2) := by
  let A := a.joint ((of_size e (b := b) g).mono hD)
  let _ : PseudoMetricSpace (Z.space.G × (Y).space.G) := A.toGauge.metric
  refine {
    I := Z.space.I
    rank := rfl
    dim := hn
    coord := Equiv.prodCongr Z.space.coord M.law.coord
    zero := h.identity
    projection := fun x y => Z.space.coord.injective.eq_iff.symm
    baseWeight := Z.space.degree
    weight := M.profile
    base_bound := hZ
    bound := fun i => by rw [sq]; exact Nat.mul_le_mul hd (h.weight i)
    graded := fun f => ?_
    z := fun i t => (1,M.law.axis i t)
    entry := fun i t => Prod.ext rfl (M.law.coord_axis i t)
    integral := fun i m => ⟨Z.space.lattice.one_mem,(h.integral _).mpr ?_⟩
    speed := ?_
    action := ?_ }
  · exact and_congr (Z.space.graded (Prod.fst ∘ f)) (M.law.mem_paths (f := Prod.snd ∘ f))
  · intro j
    rw [GradedGroup.coord_axis,Pi.single_apply]
    exact ⟨if j = i then m else 0,by split <;> simp_all⟩
  · intro j t
    rw [dist_comm]
    refine (A.toGauge.delta_le _ _).trans ?_
    rw [inv_one,mul_one]
    change max (a.size 1) (min 1 (b.data.L * ‖M.law.coord (M.law.axis j t)‖)) ≤ _
    rw [CompactGauge.one a.toCompactGauge,GradedGroup.coord_axis]
    refine max_le (by positivity) ((min_le_right _ _).trans ?_)
    refine mul_le_mul h.lip ?_ (norm_nonneg _) (Nat.cast_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i
    simp only [Pi.single_apply]
    split
    · exact (Real.norm_eq_abs _).le
    simp
  intro x i t
  exact ⟨congrArg Z.space.coord (mul_one _),congrArg Z.space.coord (one_mul _),
    fun _ hj => axis_action (b := b) h hj x.2 t⟩

end SignalGauge
end SarnakK.PrimeTransfer.MarkWave
