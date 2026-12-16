module

public import SarnakK.MarkWaveChartMetric

/-!
# Splitting the projection kernel of an aligned subgroup chart
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag.RationalChart
open NumberField Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s b : ℕ} {U : Flag e S d k s} (C : RationalChart U b)

def linePoint (i : Fin C.r) (t : ℝ) : C.H := C.Y.symm (Pi.single (.inr i) t)

theorem line_zero (i : Fin C.r) (t : ℝ) (j : Fin C.a) :
    C.Y (C.linePoint i t) (.inl j) = 0 := by
  simp [linePoint]

theorem line_ne (i : Fin C.r) (t : ℝ) (j : Fin C.a ⊕ Fin C.r) (hj : j ≠ Sum.inr i) :
    C.Y (C.linePoint i t) j = 0 := by
  rw [linePoint,Equiv.apply_symm_apply,Pi.single_eq_of_ne hj]

theorem line_norm (i : Fin C.r) (t : ℝ) : ‖C.Y (C.linePoint i t)‖ ≤ |t| := by
  rw [linePoint,Equiv.apply_symm_apply]
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro j
  rw [Pi.single_apply]
  split
  · exact (Real.norm_eq_abs _).le
  simp

theorem line_integral (ha : C.Aligned) (i : Fin C.r) (n : ℤ) : C.linePoint i n ∈ C.lattice := by
  apply ha
  intro j
  rw [linePoint,Equiv.apply_symm_apply,Pi.single_apply,Nat.cast_one]
  split
  · exact ⟨n,by rw [one_mul]⟩
  exact ⟨0,by simp⟩

theorem line_kernel (i : Fin C.r) (t : ℝ) : S.φ (C.ι (C.linePoint i t)) = 1 := by
  refine (C.base (C.linePoint i t) 1 ?_).trans (by rw [map_one,map_one])
  intro j
  rw [C.line_zero,C.law.zero,Pi.zero_apply]

def flag (h : U.Arithmetic) (ha : C.Aligned) :
    let _ := C.metric
    Bundle.Flag e C.bundle C.r (chartCost s b) s := by
  let _ := C.metric
  refine {
    I := Fin C.a
    rank := rfl
    dim := by rw [Fintype.card_fin]; exact C.dim.trans (chartCost_le _ _)
    coord := C.Y.trans (Equiv.sumArrowEquivProdArrow _ _ _)
    zero := funext fun j => congrFun C.law.zero (.inr j)
    projection := fun x y => (C.base_iff x y).trans funext_iff.symm
    baseWeight := fun i => C.w (.inl i)
    weight := fun i => C.w (.inr i)
    base_bound := fun _ => C.bound _
    bound := fun _ => C.bound _
    graded := ?_
    z := C.linePoint
    entry := ?_
    integral := C.line_integral ha
    speed := fun i t => (C.size h _).trans
      (mul_le_mul_of_nonneg_left (C.line_norm i t) (Nat.cast_nonneg _))
    action := ?_ }
  · intro f
    rw [show C.bundle.paths = C.paths from rfl,C.graded]
    constructor
    · exact fun hf => ⟨fun i => hf (.inl i),fun i => hf (.inr i)⟩
    rintro ⟨hl,hr⟩ (i|i)
    · exact hl i
    exact hr i
  · intro i t
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · change C.Y (C.linePoint i t) (.inl j) = C.Y 1 (.inl j)
      rw [C.line_zero,C.law.zero,Pi.zero_apply]
    change C.Y (C.linePoint i t) (.inr j) = _
    simp [linePoint,Pi.single_apply]
  intro x i t
  have h₁ : S.φ (C.ι (x * C.linePoint i t)) = S.φ (C.ι x) := by
    rw [map_mul,map_mul,C.line_kernel,mul_one]
  have h₂ : S.φ (C.ι (C.linePoint i t * x)) = S.φ (C.ι x) := by
    rw [map_mul,map_mul,C.line_kernel,one_mul]
  refine ⟨funext ((C.base_iff _ _).mp h₁),funext ((C.base_iff _ _).mp h₂),?_⟩
  intro j hj
  have hs : ∀ l, C.space.coord (C.linePoint i t) l ≠ 0 →
      C.space.degree (.inr j) ≤ C.space.degree l := by
    intro l hl
    by_cases hl' : l = Sum.inr i
    · rw [hl']
      exact C.order hj
    change C.Y (C.linePoint i t) l ≠ 0 at hl
    exact (hl (C.line_ne i t l hl')).elim
  have he : C.space.coord (C.linePoint i t) (.inr j) = (Pi.single i t : Fin C.r → ℝ) j := by
    change C.Y (C.linePoint i t) (.inr j) = _
    simp [linePoint,Pi.single_apply]
  have hu := C.space.high_add C.law C.pos x (C.linePoint i t) (.inr j) (.inr hs)
  have hv := C.space.high_add C.law C.pos (C.linePoint i t) x (.inr j) (.inl hs)
  rw [he] at hu hv
  rw [add_comm] at hv
  exact ⟨hu,hv⟩

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag.RationalChart
