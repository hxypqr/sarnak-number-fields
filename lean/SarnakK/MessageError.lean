module

public import SarnakK.RowLoss

/-!
# Jensen and the weighted triangle inequality for finite messages
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open scoped Classical

variable {B D V X : Type} [Fintype B] [Fintype D] [Fintype V] [Fintype X]
    {L : D → Type} [∀ d, Fintype (L d)]

private theorem sum_triangle {I : Type} [Fintype I] (w x y z : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) {e t : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t)
    (ha : (∑ i, w i * (x i - y i)^2) ≤ e^2)
    (hb : (∑ i, w i * (y i - z i)^2) ≤ t^2) :
    (∑ i, w i * (x i - z i)^2) ≤ (e+t)^2 := by
  let a i := w i * (x i - y i)^2
  let b i := w i * (y i - z i)^2
  let u i := w i * (x i - y i) * (y i - z i)
  have h₁ (i : I) (_ : i ∈ (Finset.univ : Finset I)) : 0 ≤ a i := mul_nonneg (hw i) (sq_nonneg _)
  have h₂ (i : I) (_ : i ∈ (Finset.univ : Finset I)) : 0 ≤ b i := mul_nonneg (hw i) (sq_nonneg _)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := u)
    h₁ h₂ (fun i _ => by unfold u a b; exact le_of_eq (by ring))
  have hu : (∑ i, u i) ≤ e * t := by
    have hsq : (∑ i, u i)^2 ≤ (e*t)^2 := by
      rw [mul_pow]
      exact hcs.trans (mul_le_mul ha hb (Finset.sum_nonneg h₂) (sq_nonneg e))
    exact le_of_sq_le_sq hsq (mul_nonneg he ht)
  have heq (i : I) : w i * (x i - z i)^2 = a i + b i + 2*u i := by
    unfold a b u
    ring
  simp only [heq,Finset.sum_add_distrib,← Finset.mul_sum]
  change (∑ i, a i) ≤ e^2 at ha
  change (∑ i, b i) ≤ t^2 at hb
  linarith only [ha,hb,hu]

theorem mse_triangle (p : B → X → ℝ) (m : B → V → ℝ)
    (hp : ∀ b x, 0 ≤ p b x) (hm : ∀ b v, 0 ≤ m b v)
    (Y A C : B → V → X → ℝ) {e t : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t)
    (ha : mse p m Y A ≤ e^2) (hb : mse p m A C ≤ t^2) :
    Real.sqrt (mse p m Y C) ≤ e+t := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg he ht,?_⟩
  let w (i : B × V × X) := m i.1 i.2.1 * p i.1 i.2.2
  let vec (Z : B → V → X → ℝ) (i : B × V × X) := Z i.1 i.2.1 i.2.2
  have hmse (Z W : B → V → X → ℝ) :
      mse p m Z W = ∑ i, w i * (vec Z i - vec W i)^2 := by
    simp only [Fintype.sum_prod_type,w,vec,mse]
  rw [hmse] at ha hb ⊢
  exact sum_triangle w _ _ _ (fun i => mul_nonneg (hm _ _) (hp _ _)) he ht ha hb

def messageError (p : B → X → ℝ) (m : B → V → ℝ) (q : B → V → D → ℝ)
    (a : ∀ d, B → X → L d) (f : ∀ d, B → V → L d → ℝ) (Y : B → V → X → ℝ) : ℝ :=
  ∑ b, ∑ v, ∑ x, m b v * p b x * ∑ d, q b v d * (Y b v x - f d b v (a d b x))^2

variable {m : B → V → ℝ} {q : B → V → D → ℝ} {β : ℝ}

omit [∀ d, Fintype (L d)] in
theorem RowLaw.jensen (h : RowLaw m q β) (p : B → X → ℝ) (hp : ∀ b x, 0 ≤ p b x)
    (a : ∀ d, B → X → L d) (f : ∀ d, B → V → L d → ℝ) (Y : B → V → X → ℝ) :
    mse p m Y (rowMean a f q) ≤ messageError p m q a f Y := by
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun v _ =>
    Finset.sum_le_sum fun x _ => ?_
  rcases h.normalized b v with he|he
  · simp [he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (h.mass b v) (hp b x))
  let u (d : D) := Y b v x - f d b v (a d b x)
  have hu : Y b v x - rowMean a f q b v x = ∑ d, q b v d * u d := by
    simp only [u,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,he,one_mul,rowMean]
  rw [hu]
  have ha (d : D) (_ : d ∈ (Finset.univ : Finset D)) := h.nonneg b v d
  have hb (d : D) (_ : d ∈ (Finset.univ : Finset D)) :=
    mul_nonneg (h.nonneg b v d) (sq_nonneg (u d))
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun d => q b v d * u d) ha hb (fun d _ => le_of_eq (by ring))
  rwa [he,one_mul] at hc

end SarnakK.Information
