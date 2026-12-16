module

public import SarnakK.RowSignModel

/-!
# Degree bounds for bilinear combinations of coordinate polynomials
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {σ : Type} {d e r : ℕ} {f g : (σ → ℝ) → ℝ}

def PolyFn (d : ℕ) (f : (σ → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ d ∧ ∀ t, f t = eval t p

namespace PolyFn

theorem mono (h : PolyFn d f) (hle : d ≤ e) : PolyFn e f := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp.trans hle,he⟩

theorem const (d : ℕ) (a : ℝ) : PolyFn (σ := σ) d (fun _ => a) :=
  ⟨C a,by simp,by simp⟩

theorem add (h : PolyFn d f) (h' : PolyFn d g) :
    PolyFn d (fun t => f t + g t) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := h'
  exact ⟨p+q,(totalDegree_add _ _).trans (max_le hp hq),by simp [he,hf]⟩

theorem sub (h : PolyFn d f) (h' : PolyFn d g) :
    PolyFn d (fun t => f t - g t) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := h'
  exact ⟨p-q,(totalDegree_sub _ _).trans (max_le hp hq),by simp [he,hf]⟩

theorem mul (h : PolyFn d f) (h' : PolyFn e g) :
    PolyFn (d+e) (fun t => f t * g t) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := h'
  exact ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add hp hq),by simp [he,hf]⟩

theorem sum {ι : Type} [Fintype ι] {F : ι → (σ → ℝ) → ℝ} (h : ∀ i, PolyFn d (F i)) :
    PolyFn d (fun t => ∑ i, F i t) := by
  choose p hp he using h
  refine ⟨∑ i, p i,?_,?_⟩
  · exact totalDegree_finsetSum_le (fun i _ => hp i)
  intro t
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => he i t)

theorem bilinear (B : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) →ₗ[ℝ] ℝ)
    {x y : (σ → ℝ) → Fin r → ℝ}
    (hx : ∀ i, PolyFn d (fun t => x t i)) (hy : ∀ i, PolyFn e (fun t => y t i)) :
    PolyFn (d+e) (fun t => B (x t) (y t)) := by
  let b := Pi.basisFun ℝ (Fin r)
  have he (u v : Fin r → ℝ) :
      B u v = ∑ i, u i * ∑ j, v j * B (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr u,map_sum,LinearMap.sum_apply,← b.sum_repr v]
    simp only [map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp [b,mul_left_comm]
  rw [show (fun t => B (x t) (y t)) = _ from funext (fun t => he (x t) (y t))]
  apply PolyFn.sum
  intro i
  apply (hx i).mul
  apply PolyFn.sum
  intro j
  simpa only [Nat.add_zero] using (hy j).mul (PolyFn.const 0 (B (b i) (b j)))

end PolyFn

end SarnakK.SimLift
