module

public import SarnakK.RaisingBridgeKernelIntegral

/-!
# A polynomial-sized clearing scale, uniform in the law and form
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open MvPolynomial

variable {p : Presentation} {M : Realization p} {s D r : ℕ}

def mulDen (M : Realization p) :=
  ∏ i, ∏ a ∈ (M.law.mulPoly i).support, ((M.law.mulPoly i).coeff a).den

theorem mulDen_pos (M : Realization p) : 0 < mulDen M :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _

theorem mulDen_dvd (M : Realization p) (i) (a) (ha : a ∈ (M.law.mulPoly i).support) :
    ((M.law.mulPoly i).coeff a).den ∣ mulDen M := by
  unfold mulDen
  exact dvd_trans (Finset.dvd_prod_of_mem (fun m => ((M.law.mulPoly i).coeff m).den) ha)
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

def denExponent (r s : ℕ) := r*(s+1)^(r+r)

theorem mulDen_bound (h : NilSize M s D) (hd : 0 < D) :
    mulDen M ≤ D^(denExponent p.dim s) := by
  let t := (s+1)^(p.dim+p.dim)
  have he : D^(denExponent p.dim s) = ∏ _j : Fin p.dim, D^t := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,mul_comm t]
    rfl
  rw [he]
  refine Finset.prod_le_prod (fun i _ => ?_)
  calc
    _ ≤ ∏ _m ∈ (M.law.mulPoly i).support, D :=
      Finset.prod_le_prod (fun m _ => (h.mul i).den m)
    _ ≤ D^t := by
      rw [Finset.prod_const]
      apply Nat.pow_le_pow_right hd
      simpa only [Fintype.card_sum,Fintype.card_fin] using (h.mul i).support_card

namespace HorizontalForm

variable (w : HorizontalForm M s D)

theorem card : w.P.support.card ≤ (s+1)^p.dim := by
  let key (a : ↥w.P.support) (i : Fin p.dim) : Fin (s+1) :=
    ⟨a.val i,Nat.lt_succ_of_le ((monomial_le_degreeOf i a.property).trans
      ((degreeOf_le_totalDegree w.P i).trans w.degree))⟩
  have hi : Function.Injective key := fun _ _ he =>
    Subtype.ext (Finsupp.ext (fun i => congrArg Fin.val (congrFun he i)))
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective key hi

theorem eval_bound {x : Space p.dim} {R : ℝ} (hR : 1 ≤ R) (hx : ∀ i, |x i| ≤ R) :
    |eval x w.realPoly| ≤ (s+1:ℝ)^p.dim * (D*R^s) := by
  have h₀ := zero_le_one.trans hR
  rw [realPoly,eval_map,eval₂_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ w.P.support, (D:ℝ)*R^s := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [abs_mul,Finset.abs_prod]
      have hb : |((w.P.coeff m:ℤ):ℝ)| ≤ (D:ℝ) := by
        rw [← Int.cast_abs,← Int.natCast_natAbs]
        exact_mod_cast w.height m
      refine mul_le_mul hb ?_ (by positivity) (Nat.cast_nonneg _)
      calc
        _ ≤ ∏ i ∈ m.support, R ^ m i := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx _) _
        _ ≤ _ := by
          rw [Finset.prod_pow_eq_pow_sum]
          exact pow_le_pow_right₀ hR ((le_totalDegree hm).trans w.degree)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast w.card) (by positivity)

theorem coefficient_bound (h : NilSize M s D) (hd : (s+1)^p.dim ≤ D) (i : Fin p.dim) :
    (w.coefficient i).natAbs ≤ D^2 := by
  have hv : ∀ k, |M.law.coord (M.gen i) k| ≤ 1 := by
    intro k
    rw [h.gen]
    by_cases hk : k = i <;> simp [hk]
  have hb : |w.value (M.gen i)| ≤ (s+1:ℝ)^p.dim * (D*1^s) := w.eval_bound le_rfl hv
  rw [w.value_gen h,← Int.cast_abs,← Int.natCast_natAbs,one_pow,mul_one] at hb
  have ht : (w.coefficient i).natAbs ≤ (s+1)^p.dim * D := by exact_mod_cast hb
  exact ht.trans ((Nat.mul_le_mul_right _ hd).trans_eq (pow_two D).symm)

variable {w} {j : Fin p.dim}

def Pivot.chart (hj : w.Pivot j) (h : NilSize M s D) (hr : p.dim = r+1) :
    KernelChart w j r where
  size := h
  pivot := hj
  indices := OmitAxis.of_dim (j := j) j hr
  scale := mulDen M * (w.coefficient j).natAbs * (w.coefficient j).natAbs
  pos := by
    have h₁ := mulDen_pos M
    have h₂ := Int.natAbs_pos.mpr hj.active
    positivity

theorem Pivot.clear (hj : w.Pivot j) (h : NilSize M s D) (hr : p.dim = r+1) :
    (hj.chart h hr).Clear (mulDen M) := ⟨rfl,mulDen_dvd M⟩

theorem Pivot.bound (hj : w.Pivot j) (h : NilSize M s D) (hr : p.dim = r+1)
    (hd : (s+1)^p.dim ≤ D) :
    (hj.chart h hr).scale ≤ D^(denExponent (r+1) s + 4) := by
  have hl := w.coefficient_bound h hd j
  have hp := (show 0 < (s+1)^p.dim by positivity).trans_le hd
  have hb := mulDen_bound h hp
  rw [hr] at hb
  refine (Nat.mul_le_mul (Nat.mul_le_mul hb hl) hl).trans_eq ?_
  rw [pow_add]
  ring

end HorizontalForm
end SarnakK.PrimeTransfer
