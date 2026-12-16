module

public import SarnakK.MarkWaveScaleLaws
public import SarnakK.MarkWaveTriangular

/-!
# Renormalizing a flag after passing to a finer subgroup of its lattice

The original path group and projection do not change. The new
coordinates divide by the lattice index and each central line runs
at the correspondingly increased speed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting
open NumberField Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B I : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s t u : ℕ}

theorem scale_single (ht : 0 < t) [DecidableEq I] (i : I) (x : ℝ) :
    rescaleEquiv I ht (Pi.single i ((t:ℝ)*x)) = Pi.single i x := by
  funext j
  change (Pi.single i ((t:ℝ)*x) : I → ℝ) j / t = _
  rw [Pi.single_apply,Pi.single_apply]
  split
  · exact mul_div_cancel_left₀ _ (by positivity)
  exact zero_div _

theorem scale_path {f : 𝓞 K → ℝ} (ht : 0 < t) :
    (Terms.monomials e d).Spans (fun v => f v / t) ↔ (Terms.monomials e d).Spans f := by
  constructor
  · intro h
    simpa only [mul_div_cancel₀ _ (show (t:ℝ) ≠ 0 by positivity)] using h.scalar t
  intro h
  simpa only [div_eq_inv_mul] using h.scalar (t:ℝ)⁻¹

namespace Bundle.Flag

variable (F : Flag e S d k s)

def scaledBundle (t : ℕ) (g : 𝓞 K → B) : Bundle K G B :=
  { S with Γ := scaledLattice F.space.coord t, base := g }

def scale (h : F.Arithmetic) (ht : 0 < t) (hu : k*t ≤ u) (g : 𝓞 K → B) :
    Flag e (F.scaledBundle t g) d u s := by
  refine {
    I := F.I
    rank := F.rank
    dim := F.dim.trans ((Nat.le_mul_of_pos_right _ ht).trans hu)
    coord := F.coord.trans (Equiv.prodCongr (rescaleEquiv F.I ht) (rescaleEquiv (Fin d) ht))
    zero := ?_
    projection := fun x y => (F.projection x y).trans (rescaleEquiv F.I ht).injective.eq_iff.symm
    baseWeight := F.baseWeight
    weight := F.weight
    base_bound := F.base_bound
    bound := F.bound
    graded := ?_
    z := fun i x => F.z i ((t:ℝ)*x)
    entry := ?_
    integral := ?_
    speed := ?_
    action := ?_ }
  · funext i
    change (F.coord 1).2 i / t = 0
    rw [F.zero,Pi.zero_apply,zero_div]
  · intro f
    change f ∈ S.paths ↔
      (∀ i, (Terms.monomials e (F.baseWeight i)).Spans (fun v => (F.coord (f v)).1 i / t)) ∧
      (∀ i, (Terms.monomials e (F.weight i)).Spans (fun v => (F.coord (f v)).2 i / t))
    rw [F.graded]
    exact and_congr (forall_congr' fun _ => (scale_path ht).symm)
      (forall_congr' fun _ => (scale_path ht).symm)
  · intro i x
    rw [Equiv.trans_apply,F.entry]
    exact Prod.ext rfl (scale_single ht i x)
  · intro i n
    apply scaling_contains
    rintro (j|j)
    · refine ⟨0,?_⟩
      change (F.coord (F.z _ _)).1 j = _
      rw [F.entry,Int.cast_zero,mul_zero]
      exact congrFun h.law.zero (.inl j)
    change ∃ a : ℤ, (F.coord (F.z _ _)).2 j = (t:ℝ) * a
    simp only [F.entry]
    by_cases hj : j = i
    · exact ⟨n,by rw [hj,Pi.single_eq_same]⟩
    exact ⟨0,by rw [Pi.single_eq_of_ne hj,Int.cast_zero,mul_zero]⟩
  · intro i x
    refine (F.speed i _).trans ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),← mul_assoc,← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (abs_nonneg _)
  intro a i x
  obtain ⟨hl,hr,ha⟩ := F.action a i ((t:ℝ)*x)
  refine ⟨congrArg (rescaleEquiv F.I ht) hl,congrArg (rescaleEquiv F.I ht) hr,?_⟩
  intro j hj
  have hx : (Pi.single i ((t:ℝ)*x) : Space d) j / t = (Pi.single i x : Space d) j :=
    congrFun (scale_single ht i x) j
  obtain ⟨h₁,h₂⟩ := ha j hj
  exact ⟨(congrArg (fun y : ℝ => y / t) h₁).trans (by rw [add_div,hx]; rfl),
    (congrArg (fun y : ℝ => y / t) h₂).trans (by rw [add_div,hx]; rfl)⟩

theorem scaled_coord (h : F.Arithmetic) (ht : 0 < t) (hu : k*t ≤ u) (g : 𝓞 K → B)
    (x : G) (i : F.space.I) :
    (F.scale h ht hu g).space.coord x i = F.space.coord x i / t := by
  cases i <;> rfl

theorem scaled_norm (h : F.Arithmetic) (ht : 0 < t) (hu : k*t ≤ u) (g : 𝓞 K → B)
    (x : G) : ‖(F.scale h ht hu g).space.coord x‖ = ‖F.space.coord x‖ / t := by
  rw [← rescale_norm ht]
  exact congrArg (fun y : F.space.I → ℝ => ‖y‖) (funext (F.scaled_coord h ht hu g x))

end Bundle.Flag
end SarnakK.PrimeTransfer.MarkWave.Lifting
