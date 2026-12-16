module

public import SarnakK.DetectKRowHeight

/-! # Linearity on the first graded quotient -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators commutatorElement

variable {I : Type} [Fintype I] {r B H L M P T d c s q : ℕ}

variable {G : Type} [Group G] {C : Model G I} {S : Scheme C}
    {x y z : G} {a : I → ℤ} {w : I ⊕ I → ℤ} {f : ℕ → G}
    {D : Chart (S.V 1) (S.V 2) B H}

theorem linear_real {u : ℝ → ℝ} (h : ∀ s t : ℝ, u (s+t) = u s + u t)
    (hb : ∃ R : ℝ, ∀ t : ℝ, |t| ≤ 1 → |u t| ≤ R) (t : ℝ) : u t = t*u 1 := by
  obtain ⟨R,hR⟩ := hb
  let F : ℝ →+ ℝ := { toFun := u
                      map_zero' := by have := h 0 0; rw [add_zero] at this; linarith
                      map_add' := h }
  have ha (n : ℕ) : (n:ℝ) * |F t - t*F 1| ≤ R+|F 1| := by
    let z := ⌊(n:ℝ)*t⌋
    let r := (n:ℝ)*t-(z:ℝ)
    have hr : |r| ≤ 1 := by
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    have hf : F r = (n:ℝ)*F t-(z:ℝ)*F 1 := by
      have hn : F ((n:ℝ)*t) = (n:ℝ)*F t := by
        simpa only [nsmul_eq_mul] using map_nsmul F n t
      have hz : F (z:ℝ) = (z:ℝ)*F 1 := by
        simpa only [zsmul_eq_mul,mul_one] using map_zsmul F z (1:ℝ)
      unfold r
      rw [map_sub,hn,hz]
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_mul,
      show (n:ℝ)*(F t-t*F 1) = F r - r*F 1 by rw [hf]; unfold r; ring]
    refine (abs_sub _ _).trans (add_le_add (hR _ hr) ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hr
  change F t = t * F 1
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n,hn⟩ := exists_nat_gt ((R+|F 1|)/|F t-t*F 1|)
  exact not_lt_of_ge (ha n) ((div_lt_iff₀ hp).mp hn)

namespace Scheme
open Layers Layers.Box

def LocallyBounded (C : Model G I) (φ : G → ℝ) :=
  ∀ v : I → ℝ, ∃ R : ℝ, ∀ t : ℝ, |t| ≤ 1 → |φ (C.log.symm (t • v))| ≤ R

theorem quotient_linear (D : Chart (S.V 1) (S.V 2) B H) {φ : G → ℝ}
    (hφ : S.F.reduced.Additive φ)
    (hz : ∀ y ∈ S.F.H 2, φ y = 0) (hb : LocallyBounded C φ)
    (hx : x ∈ S.F.H 1) :
    φ x = ∑ v : D.S, D.coeff v (C.log x) * φ (C.log.symm (Short.row v.val)) := by
  have hcon {x y : G} (hx : x ∈ S.F.H 1) (hy : y ∈ S.F.H 1)
      (hd : C.log x - C.log y ∈ S.V 2) : φ x = φ y := by
    have hh := hz _ (S.congr_of_log hx hy hd)
    rwa [hφ.div (show x ∈ S.F.reduced.H 0 from hx) (show y ∈ S.F.reduced.H 0 from hy),
      sub_eq_zero] at hh
  have hplus {u v : I → ℝ} (hu : u ∈ S.V 1) (hv : v ∈ S.V 1) :
      φ (C.log.symm (u+v)) = φ (C.log.symm u) + φ (C.log.symm v) := by
    have hu' := S.exp_mem.mpr hu
    have hv' := S.exp_mem.mpr hv
    rw [← hφ.mul (show C.log.symm u ∈ S.F.reduced.H 0 from hu')
      (show C.log.symm v ∈ S.F.reduced.H 0 from hv')]
    apply Eq.symm
    apply hcon ((S.F.H 1).mul_mem hu' hv') (S.exp_mem.mpr ((S.V 1).add_mem hu hv))
    simpa only [Equiv.apply_symm_apply] using S.log_mul hu' hv'
  let y := fun v : D.S => D.coeff v (C.log x) • Short.row v.val
  have hy (v : D.S) : y v ∈ S.V 1 := (S.V 1).smul_mem _ (D.mem v)
  have hm (U : Finset D.S) : ∑ v ∈ U, y v ∈ S.V 1 := (S.V 1).sum_mem (fun v _ => hy v)
  have ht (U : Finset D.S) :
      φ (C.log.symm (∑ v ∈ U, y v)) = ∑ v ∈ U, φ (C.log.symm (y v)) := by
    induction U using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty,C.exp_zero,hφ.one]
    | @insert v U hv ih =>
      rw [Finset.sum_insert hv,Finset.sum_insert hv,hplus (hy v) (hm U),ih]
  have he := hcon hx (S.exp_mem.mpr (hm Finset.univ)) (by
    rw [Equiv.apply_symm_apply]
    exact D.decompose ((S.mem _ _).mp hx))
  rw [he,ht]
  apply Finset.sum_congr rfl
  intro v _
  have hh (s t : ℝ) := hplus ((S.V 1).smul_mem s (D.mem v)) ((S.V 1).smul_mem t (D.mem v))
  simpa only [one_smul] using linear_real (u := fun t => φ (C.log.symm (t • Short.row v.val)))
    (fun a b => by rw [add_smul]; exact hh a b) (hb _) (D.coeff v (C.log x))

theorem bracket_formula (D : Chart (S.V 1) (S.V 2) B H)
    (hφ : S.square.F.Additive (C.double.char w))
    (hb : ∀ x, LocallyBounded C (bracket (C.double.char w) x))
    (hx : x ∈ S.F.H 1) (hy : y ∈ S.F.H 1) :
    bracket (C.double.char w) x y = ∑ v : D.S, D.coeff v (C.log y) *
      ∑ u : D.S, D.coeff u (C.log x) *
        bracket (C.double.char w) (C.log.symm (Short.row u.val)) (C.log.symm (Short.row v.val)) := by
  have hh {x y : G} (hx : x ∈ S.F.H 1) (hy : y ∈ S.F.H 1) :=
    quotient_linear D (bracket_right hφ hx) (fun _ hz => vert_comm hφ hx hz) (hb x) hy
  rw [hh hx hy]
  apply Finset.sum_congr rfl
  intro v _
  have hv := S.exp_mem.mpr (D.mem v)
  rw [antisymm hφ hv hx,hh hv hx,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [antisymm hφ hv (S.exp_mem.mpr (D.mem u)),mul_neg]

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
