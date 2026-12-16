module

public import SarnakK.MixedKNormalize
public import SarnakK.SignBridgeFlatMain

/-!
# From a common Hessian to affine increments in the horizontal variables

Only the values of the Hessian in a ball enlarged by one are used.
The estimate is independent of the size of the common matrix.
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open scoped BigOperators Classical
open SimLift TwoStep ColourMatrix

variable {ι : Type} [Fintype ι] {r : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "D" => (ι → ℝ)
local notation "G" => ((Fin r → ℝ) × ℝ)

open Flatten

def Hessian (f : D → ℝ) (H : ι × ι → D → ℝ) : Prop :=
  ∃ p : D → D,
    (∀ x u : D, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => f (x+s • u)) (pair (p (x+t • u)) u) t) ∧
    (∀ x : D, ∀ j k : ι, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => p (x+s • Pi.basisFun ℝ ι j) k)
        (H (j,k) (x+t • Pi.basisFun ℝ ι j)) t)

theorem line_estimate {f f' : ℝ → ℝ} {a M : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hm : ∀ t ∈ Set.Ico (0:ℝ) 1, |f' t - a| ≤ M) :
    |f 1 - f 0 - a| ≤ M := by
  have hd (t : ℝ) : HasDerivAt (fun s => f s - s*a) (f' t-a) t := by
    have h' := (hasDerivAt_id' t).mul_const a
    rw [one_mul] at h'
    exact (hf t).sub h'
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs]; exact hm t ht)
  simpa only [zero_mul,one_mul,sub_zero,Real.norm_eq_abs,sub_right_comm] using h

theorem Hessian.affine {f : D → ℝ} {H : ι × ι → D → ℝ} {A : ι × ι → ℝ}
    {B S : ℝ} (h : Hessian f H)
    (ha : ∀ i x, ‖x‖ ≤ B+1 → |H i x - A i| ≤ S)
    (j : ι) (u : D) (hu : ‖u‖ ≤ B) :
    let v := Pi.basisFun ℝ ι j
    |(f (u+v) - f u) - (f v - f 0) - pair (fun k => A (j,k)) u| ≤
      (Fintype.card ι:ℝ)*(S*B) := by
  intro v
  obtain ⟨p,hp,hh⟩ := h
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [Pi.basisFun_apply,Pi.norm_single,norm_one]
  have hx (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : ‖t • u‖ ≤ B := by
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans hu
  have h₁ (x : D) (hx : ‖x‖ ≤ B) (k : ι) :
      |p (x+v) k - p x k - A (j,k)| ≤ S := by
    have h' : ∀ t ∈ Set.Ico (0:ℝ) 1, |H (j,k) (x+t • v) - A (j,k)| ≤ S := by
      intro t ht
      refine ha _ _ ((norm_add_le _ _).trans (add_le_add hx ?_))
      rw [norm_smul,hv,mul_one,Real.norm_of_nonneg ht.1]
      exact ht.2.le
    simpa only [one_smul,zero_smul,add_zero] using line_estimate (hh x j k) h'
  let valderiv (t : ℝ) := pair (p (v+t • u)) u - pair (p (t • u)) u
  have hd (t : ℝ) :
      HasDerivAt (fun s : ℝ => f (v+s • u) - f (s • u)) (valderiv t) t := by
    have h' := hp 0 u t
    simp only [zero_add] at h'
    exact (hp v u t).sub h'
  have he (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
      |valderiv t - pair (fun k => A (j,k)) u| ≤ (Fintype.card ι:ℝ)*(S*B) := by
    unfold valderiv pair
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply sum_bound
    intro k
    rw [← sub_mul,← sub_mul,abs_mul,add_comm v]
    exact mul_le_mul (h₁ _ (hx t ht) k) (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm u k).trans hu) (abs_nonneg _)
      ((abs_nonneg _).trans (h₁ _ (hx t ht) k))
  simpa only [one_smul,zero_smul,add_zero,add_comm v u] using line_estimate hd he

variable {A I : Type} {F : Finset ((A × I) × (A × I))}
  {L : SkewLaw r} {W : Fin r → ι → ℝ}
  {g : A → (ι → ℝ) → (Fin r → ℝ) × ℝ}
  {Δ : ((A × I) × (A × I)) → ι → ℝ} {M S η : ℝ}

theorem differences_of_hessian {B : ℝ} {H : A → Jet ι (ι × ι)} {d : ℕ}
    {a : ι × ι → ℝ} (hΔ : ∀ e ∈ F, ‖Δ e‖ ≤ B)
    (hh : ∀ x, Hessian (fun u => centre L W u (g x u)) (fun i => H x i 0 Fin.elim0))
    (hf : ∀ e ∈ F, Flat (H e.2.1) d (B+1) S a) :
    AffineDifferences F L W g Δ ((Fintype.card ι:ℝ)*(S*B)) := by
  intro j
  refine ⟨fun k => a (j,k),fun e he => ?_⟩
  have h := (hh e.2.1).affine (hf e he).1 j (-Δ e) (by rw [norm_neg]; exact hΔ e he)
  simpa only [increment,zero_add,pair,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,
    sub_neg_eq_add] using h

end SarnakK.MixedCentral
