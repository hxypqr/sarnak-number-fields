module

public import SarnakK.DetectKPowerControl

/-! # Uniform speed coefficients and rational inversion of the logarithm -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


variable {x : X.G}

def speedCost (s : ℕ) := powerCost s (s+1)+1

theorem Control.coefficients (h : Control A B) (hx : ShortVector B (X.coord x)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B^speedCost s ∧
      ∀ i j, j ≤ s → |(A.powerPoly x i).coeff j| ≤ (B^speedCost s:ℕ) ∧
        Denom q ((A.powerPoly x i).coeff j) := by
  obtain ⟨q,hq,hq',hh⟩ := h.powers hx (s+1)
  rw [speedCost,pow_succ]
  refine ⟨q*blendDen s,Nat.mul_pos hq (blendDen_pos _),Nat.mul_le_mul hq' h.denominator,?_⟩
  intro i j hj
  rw [← blend_coeff ((A.power_degree x i).trans (A.bound i)) (A.nat_powers x i).choose_spec.2]
  constructor
  · have ht (n : ℕ) (_ : 1 ≤ n) (hn : n ≤ s+1) :
        |X.coord (x^n) i| ≤ (B^powerCost s (s+1):ℕ) := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans (hh n hn).1.norm_le
    rw [Nat.cast_mul]
    exact (blend_bound (Nat.cast_nonneg _) hj ht).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.blend) (Nat.cast_nonneg _))
  have ht (n : ℕ) (_ : 1 ≤ n) (hn : n ≤ s+1) :
      Cong 1 q (X.coord (x^n) i) (X.coord (x^n) i) :=
    Cong.same ((hh n hn).2 i).choose_spec
  exact denom_of_cong (blend_cong hj ht)

theorem Control.logarithm (h : Control A B) (hx : ShortVector B (X.coord x)) :
    ShortVector (B^speedCost s) (X.lieCoord s x) := by
  have hs := (A.positive A.j).trans_le (A.bound _)
  obtain ⟨q,hq,hq',hh⟩ := h.coefficients hx
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_,q,hq,hq',?_⟩
  · intro i
    rw [A.log_flow,Real.norm_eq_abs]
    exact (hh i 1 hs).1
  intro i
  rw [A.log_flow]
  exact (hh i 1 hs).2

def inverseStep (s : ℕ) := speedCost s*2*2

def pointCost (s : ℕ) := inverseStep s ^ s

theorem inverse_pos (s : ℕ) : 0 < inverseStep s := by unfold inverseStep speedCost; positivity

theorem Control.inverse (h : Control A B) (hx : ShortVector B (X.lieCoord s x)) :
    ShortVector (B^pointCost s) (X.coord x) := by
  have h₀ := h.pos
  have hS : 0 < speedCost s := Nat.succ_pos _
  have hi := inverse_pos s
  have aux (n : ℕ) : ∃ w, ShortVector (B^(inverseStep s ^ n)) w ∧
      ∀ i, X.degree i ≤ n → w i = X.coord x i := by
    induction n with
    | zero =>
      exact ⟨0,ShortVector.zero (by positivity),fun i hi => ((A.positive i).not_ge hi).elim⟩
    | succ n ih =>
      obtain ⟨w,hw,he⟩ := ih
      let N := B^(inverseStep s ^ n)
      have hb : B ≤ N := Nat.le_self_pow (by positivity) B
      have hn := h₀.trans_le hb
      let u := X.coord.symm w
      have hu : X.coord u = w := X.coord.apply_symm_apply _
      have hv := (h.mono hb).logarithm (x := u) (by rw [hu]; exact hw)
      have hN : N ≤ N^speedCost s := Nat.le_self_pow hS.ne' N
      have h₂ : 2 ≤ N^speedCost s := (h.two.trans hb).trans hN
      have ha := hv.sub (hw.mono hN) h₂
      have h₃ := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (N^speedCost s)
      have ha' := (hx.mono ((hb.trans hN).trans h₃)).sub ha (h₂.trans h₃)
      refine ⟨X.lieCoord s x-(X.lieCoord s u-w),?_,?_⟩
      · rw [pow_succ (inverseStep s),pow_mul B,show inverseStep s = speedCost s*2*2 from rfl,
          pow_mul _ _ 2,pow_mul _ _ 2]
        exact ha'
      intro i hdeg
      have hd := A.log_delta (x := x) (y := u) i (fun j hj => by rw [hu,he j (by omega)])
      rw [hu] at hd
      simp only [Pi.sub_apply]
      linarith only [hd]
  obtain ⟨w,hw,he⟩ := aux s
  rwa [show w = X.coord x from funext fun i => he i (A.bound i)] at hw

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
