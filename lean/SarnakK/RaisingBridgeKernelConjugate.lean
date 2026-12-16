module

public import SarnakK.RaisingBridgeKernelLipschitz

/-!
# Polynomial distortion of conjugation on growing coordinate balls
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

namespace KernelGrowth

variable {p : Presentation} {M : Realization p} {s D t : ℕ}

def pairExp (s t : ℕ) := 4+t*s
def conjExp (s t : ℕ) := pairExp s (t+pairExp s t) + pairExp s t

structure Good (M : Realization p) (s D : ℕ) : Prop where
  size : NilSize M s D
  two : 2 ≤ D
  degree : s+1 ≤ D
  card : (s+1)^(p.dim+p.dim) ≤ D

namespace Good

variable (h : Good M s D)

include h

theorem one : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D from le_trans (by decide) h.two)

theorem pair :
    (lawCost p.dim s D : ℝ) * ((D:ℝ)^t)^s ≤ (D:ℝ)^(pairExp s t) := by
  rw [pairExp,pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast law_cost_small h.two h.degree h.card) (by positivity)

theorem product {x y : M.G} (hx : ‖M.law.coord x‖ ≤ (D:ℝ)^t)
    (hy : ‖M.law.coord y‖ ≤ (D:ℝ)^t) :
    ‖M.law.coord (x*y)‖ ≤ (D:ℝ)^(pairExp s t) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [M.law.mulLaw]
  exact (polynomial_size (h.size.mul i) (by simp : Fintype.card (Fin p.dim ⊕ Fin p.dim) ≤
    p.dim+p.dim) (one_le_pow₀ h.one) (pair_norm hx hy)).trans h.pair

theorem lip {x y u v : M.G} (hx : ‖M.law.coord x‖ ≤ (D:ℝ)^t)
    (hy : ‖M.law.coord y‖ ≤ (D:ℝ)^t) (hu : ‖M.law.coord u‖ ≤ (D:ℝ)^t)
    (hv : ‖M.law.coord v‖ ≤ (D:ℝ)^t)
    {δ : ℝ} (h₁ : ‖M.law.coord x-M.law.coord u‖ ≤ δ)
    (h₂ : ‖M.law.coord y-M.law.coord v‖ ≤ δ) :
    ‖M.law.coord (x*y)-M.law.coord (u*v)‖ ≤ (D:ℝ)^(pairExp s t) * δ :=
  (law_product_lip h.size le_rfl (one_le_pow₀ h.one) hx hy hu hv h₁ h₂).trans
    (mul_le_mul_of_nonneg_right h.pair ((norm_nonneg _).trans h₁))

theorem conjugation {a x : M.G} (ha : ‖M.law.coord a‖ ≤ (D:ℝ)^t)
    (hi : ‖M.law.coord a⁻¹‖ ≤ (D:ℝ)^t) (hx : ‖M.law.coord x‖ ≤ (D:ℝ)^t) :
    ‖M.law.coord (a*x*a⁻¹)‖ ≤ (D:ℝ)^(conjExp s t) * ‖M.law.coord x‖ := by
  have hz : ‖M.law.coord 1‖ ≤ (D:ℝ)^t := by rw [h.size.identity,norm_zero]; positivity
  have hf := h.lip ha hx ha hz (δ := ‖M.law.coord x‖)
    (by rw [sub_self,norm_zero]; positivity) (by rw [h.size.identity,sub_zero])
  rw [mul_one] at hf
  have h₁ := pow_le_pow_right₀ h.one (Nat.le_add_right t (pairExp s t))
  have h₂ := pow_le_pow_right₀ h.one (Nat.le_add_left (pairExp s t) t)
  have he := h.lip ((h.product ha hx).trans h₂) (hi.trans h₁) (ha.trans h₁) (hi.trans h₁)
    hf (by rw [sub_self,norm_zero]; positivity)
  rw [mul_inv_cancel,h.size.identity,sub_zero,← mul_assoc,← pow_add] at he
  exact he

end Good
end KernelGrowth

namespace KernelChart
open PowerPath KernelGrowth

variable {p : Presentation} {M : Realization p} {s D r E n : ℕ}
    {w : HorizontalForm M s D} {j : Fin p.dim} {a : KernelChart w j r}

def lineBox (s n : ℕ) := globalDegree s + (insertExponent s n + 1)

def loss (s n : ℕ) := 1 + (conjExp s (lineBox s n) + (insertExponent s n + 1))

theorem Bounded.distortion (h : a.Bounded n) (hd : 2 ≤ D) (hs : s+1 ≤ D)
    (he : D ≤ E) (hc : lipConstant r s ≤ D) (hg : globalConstant s ≤ D)
    (t : ℝ) (ht : |t| ≤ (E:ℝ)+1) (x : ↥w.kernel) :
    min 2 (p.L * ‖M.law.coord (line M j t * x.val * (line M j t)⁻¹)‖) ≤
      (E:ℝ)^(loss s n) * ‖a.coord x‖ := by
  have hD : (D:ℝ) ≤ E := by exact_mod_cast he
  have hE := h.one.trans hD
  by_cases hx : ‖a.coord x‖ ≤ 1
  · let g : Good M s E := ⟨a.size.mono le_rfl he,hd.trans he,hs.trans he,h.small.trans he⟩
    have hu (y : ℝ) (hy : |y| ≤ (E:ℝ)+1) :
        ‖M.law.coord (line M j y)‖ ≤ (E:ℝ)^lineBox s n :=
      (global_bound a.size h.one (by exact_mod_cast h.small) he (hd.trans he) hg j y hy).trans
        (pow_le_pow_right₀ hE (Nat.le_add_right _ _))
    have hi : line M j (-t) = (line M j t)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one,← line_add _ a.size.exactAction,neg_add_cancel,
        line_zero _ a.size.exactAction]
    have hb := hu (-t) (by rwa [abs_neg])
    rw [hi] at hb
    have hh := (h.lipschitz hc hx).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hD _) (norm_nonneg _))
    have hv := (hh.trans (mul_le_of_le_one_right (by positivity) hx)).trans
      (pow_le_pow_right₀ hE (Nat.le_add_left _ (globalDegree s)))
    refine (min_le_right _ _).trans ?_
    rw [loss,pow_add (E:ℝ) 1,pow_one,pow_add (E:ℝ) (conjExp s (lineBox s n)),
      mul_assoc (E:ℝ),mul_assoc ((E:ℝ)^conjExp s (lineBox s n))]
    exact mul_le_mul (a.size.lip.trans hD)
      ((g.conjugation (hu _ ht) hb hv).trans (mul_le_mul_of_nonneg_left hh
        (by positivity))) (norm_nonneg _) (by positivity)
  refine (min_le_left _ _).trans ?_
  have h₂ : 2 ≤ (E:ℝ) := by exact_mod_cast hd.trans he
  exact (h₂.trans (le_self_pow₀ hE (by unfold loss; omega))).trans
    (le_mul_of_one_le_right (by positivity) (le_of_not_ge hx))

end KernelChart
end SarnakK.PrimeTransfer
