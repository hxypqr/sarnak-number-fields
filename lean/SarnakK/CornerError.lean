module

public import SarnakK.CornerLift

/-!
# Separating the exceptional set from the approximation error
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {n : ℕ}

variable {H : Type} [AddCommGroup H] {B U E : Finset G} {ρ : G →+ H}

def massCost (D : Finset H) (v : ℝ) (x : H) : ℝ := if x ∈ D then v else 0

omit [AddCommGroup H] in
theorem massCost_nonneg (D : Finset H) {v : ℝ} (hv : 0 ≤ v) (x : H) :
    0 ≤ massCost D v x := by unfold massCost; split <;> simp [hv]

theorem massCost_sum [Fintype H] (D : Finset G) (ρ : G →+ H) {v : ℝ} (hv : 0 ≤ v) :
    ∑ x, massCost (D.image ρ) v x ≤ (D.card : ℝ) * v := by
  simp only [massCost,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_image_le) hv

theorem CornerTable.conjugate {g : G → ℂ} {s m : ℕ} {δ : ℝ}
    (h : CornerTable g s m δ) : CornerTable (fun x => conj (g x)) s m δ := by
  obtain ⟨π,v,hv,ha⟩ := h
  refine ⟨π,fun x => conj (v x),fun x => by simpa using hv x,?_⟩
  intro x t ht
  simpa [← map_sub] using ha x t ht

theorem corner_scalar {a b c u v : ℂ} {δ r : ℝ} (ha : ‖a‖ ≤ 1)
    (hu : ‖u‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hb : ‖b-c‖ ≤ δ) (hd : ‖u-v‖ ≤ r) :
    |(a * (u*b)).re - (a * (v*c)).re| ≤ δ + r := by
  rw [← Complex.sub_re, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans ?_
  rw [show u*b-v*c = u*(b-c)+(u-v)*c by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hb)
    ((mul_le_of_le_one_right (norm_nonneg _) hc).trans hd)

theorem FitsCorners.shift {L : H → G} (h : FitsCorners B U (n+2) ρ L)
    {x : G} (hx : x ∈ B) {t : List G} (ht : t.length = n+2)
    (hu : ∀ a ∈ t, x+a ∈ U) {u : G → ℂ} (hm : UnitTest u)
    (he : x ∉ E → ∀ a ∈ U, ∀ b ∈ U, u (x+a-b) = u x) :
    ‖u x - readCut (u ∘ L) (t.map ρ) (ρ x)‖ ≤ massCost (E.image ρ) 2 (ρ x) := by
  by_cases hy : ρ x ∈ E.image ρ
  · rw [massCost,ite_eq_left hy]
    exact (norm_sub_le _ _).trans ((add_le_add (hm x) (hm _)).trans (by norm_num))
  have hxE : x ∉ E := fun hE => hy (mem_image_of_mem ρ hE)
  cases t with
  | nil => simp at ht
  | cons a t =>
    cases t with
    | nil => simp at ht
    | cons b t =>
      have ha := hu a (by simp)
      have hb := hu b (by simp)
      simp only [readCut,List.map_cons,List.headD_cons,List.tail_cons,Function.comp_apply,
        ← map_add,← map_sub,massCost,ite_eq_right hy]
      rw [show x+a-b = x+(x+a)-(x+b) by abel,(h x hx).2.1 _ ha _ hb,he hxE _ ha _ hb]
      simp

end SarnakK.DifferenceLaw
