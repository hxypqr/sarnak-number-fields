module

public import SarnakK.MixedKColumn

/-!
# Integral polynomial right factors in a two-step law

Alternation with integral structure constants preserves integral
polynomials under right translation, with a doubled degree bound in
the centre.
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open SimLift MvPolynomial TwoStep
open scoped Classical BigOperators

variable {σ : Type} {d e r : ℕ} {f g : (σ → ℝ) → ℝ}

def IntFn (d : ℕ) (f : (σ → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial σ ℤ, p.totalDegree ≤ d ∧ ∀ t, f t = intEval p t

namespace IntFn

theorem mono (h : IntFn d f) (hle : d ≤ e) : IntFn e f := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp.trans hle,he⟩

theorem const (d : ℕ) (a : ℤ) : IntFn (σ := σ) d (fun _ => (a:ℝ)) :=
  ⟨C a,by rw [totalDegree_C]; exact Nat.zero_le _,by simp [intEval]⟩

theorem add (h : IntFn d f) (h' : IntFn d g) :
    IntFn d (fun t => f t + g t) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := h'
  exact ⟨p+q,(totalDegree_add _ _).trans (max_le hp hq),by simp [he,hf,intEval]⟩

theorem sub (h : IntFn d f) (h' : IntFn d g) :
    IntFn d (fun t => f t - g t) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := h'
  exact ⟨p-q,(totalDegree_sub _ _).trans (max_le hp hq),by simp [he,hf,intEval]⟩

theorem mul (h : IntFn d f) (h' : IntFn e g) :
    IntFn (d+e) (fun t => f t * g t) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := h'
  exact ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add hp hq),by simp [he,hf,intEval]⟩

theorem sum {ι : Type} [Fintype ι] {F : ι → (σ → ℝ) → ℝ} (h : ∀ i, IntFn d (F i)) :
    IntFn d (fun t => ∑ i, F i t) := by
  choose p hp he using h
  refine ⟨∑ i, p i,?_,?_⟩
  · exact totalDegree_finsetSum_le (fun i _ => hp i)
  intro t
  unfold intEval
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => he i t)

theorem bilinear (L : SkewLaw r)
    {x y : (σ → ℝ) → Fin r → ℝ}
    (hx : ∀ i, IntFn d (fun t => x t i)) (hy : ∀ i, IntFn e (fun t => y t i)) :
    IntFn (d+e) (fun t => L.B (x t) (y t)) := by
  let b := Pi.basisFun ℝ (Fin r)
  have he (u v : Fin r → ℝ) :
      L.B u v = ∑ i, u i * ∑ j, v j * L.B (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr u,map_sum,LinearMap.sum_apply,← b.sum_repr v]
    simp only [map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp [b,mul_left_comm]
  rw [show (fun t => L.B (x t) (y t)) = _ from funext (fun t => he (x t) (y t))]
  apply IntFn.sum
  intro i
  apply (hx i).mul
  apply IntFn.sum
  intro j
  obtain ⟨n,hn⟩ := L.int (Pi.single i 1) (Pi.single j 1)
  rw [basis_column,basis_column] at hn
  have hc : IntFn (σ:=σ) 0 (fun _ => L.B (b i) (b j)) := by
    simp only [b,hn]
    exact IntFn.const 0 n
  simpa only [Nat.add_zero] using (hy j).mul hc


end IntFn

def IntegralPair (d : ℕ) (R : (σ → ℝ) → (Fin r → ℝ) × ℝ) : Prop :=
  (∀ i, IntFn d (fun t => (R t).1 i)) ∧ IntFn (d+d) (fun t => (R t).2)

theorem IntegralPair.shift (L : SkewLaw r)
    {R : (σ → ℝ) → (Fin r → ℝ) × ℝ} (hR : IntegralPair d R)
    {P Q : (σ → ℝ) → Fin r → ℝ}
    (hp : ∀ i, IntFn d (fun t => P t i)) (hq : ∀ i, IntFn d (fun t => Q t i)) :
    IntegralPair d (fun t => mul L.B (mul L.B (Q t,0) (R t)) (inverse (P t,0))) := by
  have hh : ∀ i, IntFn d (fun t => (Q t+(R t).1) i) :=
    fun i => (hq i).add (hR.1 i)
  constructor
  · intro i
    simpa only [TwoStep.mul,inverse,Pi.add_apply,Pi.neg_apply,sub_eq_add_neg] using
      (hh i).sub (hp i)
  have hv := IntFn.bilinear L (x:=Q) (y:=fun t => (R t).1) hq hR.1
  have hw := IntFn.bilinear L (x:=fun t => Q t + (R t).1) (y:=P) hh hp
  simpa only [TwoStep.mul,inverse,zero_add,neg_zero,add_zero,map_neg,sub_eq_add_neg]
    using (hR.2.add hv).sub hw

end SarnakK.MixedCentral
