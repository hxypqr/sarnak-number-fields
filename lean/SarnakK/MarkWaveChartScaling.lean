module

public import SarnakK.MarkWaveRationalChart
public import SarnakK.MarkWaveScaleMap

/-!
# Clearing a subgroup chart by a single dilation

The map to the ambient group is evaluated at t times the new
coordinate. The backward and projected inverse maps are divided by t.
The ambient lattice then contains all integral coordinate vectors.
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
    {S : Bundle K G B} {d k s b t m : ℕ} {U : Flag e S d k s} (C : RationalChart U b)

def rescale (ht : 0 < t) : RationalChart U (dilationCost (s+1) b t) := by
  have h₁ : b ≤ dilationCost (s+1) b t := Nat.le_mul_of_pos_right _ (pow_pos ht _)
  let Y := C.Y.trans (rescaleEquiv _ ht)
  have he (x) (i) : Y x i = C.Y x i / t := rfl
  refine {
    H := C.H
    ι := C.ι
    a := C.a
    r := C.r
    smaller := C.smaller
    dim := C.dim.trans h₁
    large := C.large.trans h₁
    Y := Y
    w := C.w
    pos := C.pos
    bound := C.bound
    order := C.order
    law := (C.law.dilate ht he).mono le_rfl
      (Nat.mul_le_mul_left b (Nat.pow_le_pow_right ht (Nat.le_succ _)))
    forward := ?_
    backward := ?_
    base := ?_
    sectionPoly := ?_ }
  · intro i
    obtain ⟨p,hp,hd,hf⟩ := C.forward i
    refine ⟨_,resize_size hp ht (f := Nat.succ) (fun _ h => Nat.succ_le_succ h),
      (resize_weight _ _).trans hd,?_⟩
    intro x
    rw [hf,eval_input ht]
    have hY : (fun j => (t:ℝ)*Y x j) = C.Y x := by
      funext j
      rw [he,mul_div_cancel₀ _ (by positivity)]
    rw [hY]
  · intro i
    obtain ⟨p,hp,hd,hf⟩ := C.backward i
    refine ⟨_,resize_size hp ht (f := fun _ => 0) (fun _ _ => Nat.zero_le _),
      (resize_weight _ _).trans hd,?_⟩
    intro x
    rw [he,hf,eval_output]
  · intro x y h
    apply C.base
    intro i
    exact (div_left_inj' (show (t:ℝ) ≠ 0 by positivity)).mp (h i)
  intro i
  obtain ⟨p,hp,hf⟩ := C.sectionPoly i
  refine ⟨_,resize_size hp ht (f := fun _ => 0) (fun _ _ => Nat.zero_le _),?_⟩
  intro x
  rw [he,hf,eval_output]

def Aligned : Prop := Contains C.Y C.lattice 1

theorem map_bound : MapBound b.factorial s C.Y U.space.coord C.ι := by
  intro i
  obtain ⟨p,hp,_,he⟩ := C.forward i
  exact ⟨_,⟨p,hp.common,fun _ => rfl⟩,he⟩

theorem aligned (h : U.Arithmetic) (hm : 0 < m) (hΓ : LatticeBound U.space.coord S.Γ m) :
    (C.rescale (Nat.mul_pos hm (Nat.factorial_pos b))).Aligned := by
  intro x hx
  have hy : Multiple C.Y (m*b.factorial) x := by
    intro i
    obtain ⟨a,ha⟩ := hx i
    change C.Y x i / ((m*b.factorial:ℕ):ℝ) = (1:ℕ) * (a:ℝ) at ha
    rw [Nat.cast_one,one_mul,div_eq_iff (by positivity),mul_comm] at ha
    exact ⟨a,ha⟩
  have hc := C.map_bound.eval (hy.rel (fun i => congrFun C.law.zero i))
  rw [map_one,cost,one_pow,mul_one] at hc
  exact Contains.mem hΓ.multiples h.law.laws (Nat.factorial_pos _) hc

theorem lattice_bound (ha : C.Aligned) (hΓ : LatticeBound U.space.coord S.Γ m) :
    LatticeBound C.Y C.lattice (b.factorial * m^s) := by
  refine ⟨?_,?_⟩
  · intro x hx i
    obtain ⟨p,hp,_,he⟩ := C.backward i
    have hh (j) : Cong 1 m (U.space.coord (C.ι x) j) (U.space.coord (C.ι x) j) := by
      obtain ⟨n,hn⟩ := hΓ.denominator _ hx j
      exact Cong.same hn
    obtain ⟨a,_,he',_,_⟩ := hp.common.eval hh
    exact ⟨a,by rw [he]; exact he'⟩
  intro x hx
  apply ha
  intro i
  obtain ⟨z,hz⟩ := hx i
  exact ⟨((b.factorial * m^s:ℕ):ℤ)*z,by rw [hz,Int.cast_mul,Int.cast_natCast,Nat.cast_one,one_mul]⟩

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag.RationalChart
