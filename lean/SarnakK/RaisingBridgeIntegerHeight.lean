module

public import SarnakK.RaisingBridgePowerHeight
public import SarnakK.RaisingBridgeNilSize

/-!
# Heights from interpolation of integer values

On each fixed integer grid the interpolation map over the rationals has
a common denominator. Integer-valued polynomials thus incur only a fixed
height loss, independent of their coefficients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open MvPolynomial

theorem integer_interpolation (ι : Type) [Fintype ι] (s : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (v : Ω → ι → ℚ) (q : Ω → MvPolynomial ι ℚ),
      (∀ a i, ∃ n : ℕ, n ≤ s ∧ v a i = n) ∧ ∀ p : MvPolynomial ι ℚ, p.totalDegree ≤ s →
      p = ∑ a, C (eval (v a) p) * q a := by
  let S := (Finset.range (s+1)).image (fun n : ℕ => (n:ℚ))
  have hs : s < S.card := by
    simp [S,Finset.card_image_of_injective _ (Nat.cast_injective (R := ℚ))]
  let Ω := ι → ↥S
  let v (a : Ω) (i : ι) : ℚ := (a i).val
  let V := restrictTotalDegree ι ℚ s
  let L : V →ₗ[ℚ] (Ω → ℚ) := {
    toFun := fun p a => eval (v a) p.val
    map_add' := by intro p q; funext a; exact map_add (eval (v a)) p.val q.val
    map_smul' := by
      intro r p
      funext a
      change eval (v a) (r • p.val) = r * eval (v a) p.val
      rw [smul_eq_C_mul,map_mul,eval_C] }
  have hi : LinearMap.ker L = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro p hp
    have hzero := LinearMap.mem_ker.mp hp
    apply Subtype.ext
    change p.val = 0
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S)
    · have hd := (mem_restrictTotalDegree ι s p.val).mp p.property
      exact fun i => (degreeOf_le_totalDegree _ i).trans_lt (hd.trans_lt hs)
    intro x hx
    exact congrFun hzero (fun i => ⟨x i,hx i⟩)
  obtain ⟨G,hG⟩ := L.exists_leftInverse_of_injective hi
  let g := V.subtype.comp G
  refine ⟨Ω,inferInstance,v,fun a => g (Pi.single a 1),?_,?_⟩
  · intro a i
    obtain ⟨n,hn,he⟩ := Finset.mem_image.mp (a i).property
    exact ⟨n,Nat.le_of_lt_succ (Finset.mem_range.mp hn),he.symm⟩
  intro p hp
  let u : V := ⟨p,(mem_restrictTotalDegree ι s p).mpr hp⟩
  have hgu : g (L u) = p := congrArg Subtype.val (LinearMap.congr_fun hG u)
  have hsum : L u = ∑ a, eval (v a) p • (Pi.single a 1 : Ω → ℚ) := by
    funext b
    rw [Finset.sum_apply]
    symm
    apply (Finset.sum_eq_single b ?_ ?_).trans
    · simp [L,u]
    · intro a _ hab
      simp [Pi.single_eq_of_ne (Ne.symm hab)]
    · simp
  calc
    p = g (L u) := hgu.symm
    _ = _ := by rw [hsum,map_sum]; simp only [map_smul,smul_eq_C_mul]

theorem rational_sum_den {Ω : Type} (z : Ω → ℤ) (f : Ω → ℚ) (T : Finset Ω) :
    (∑ a ∈ T, (z a:ℚ) * f a).den ≤ ∏ a ∈ T, (f a).den := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine (Nat.le_of_dvd (by positivity) (Rat.add_den_dvd _ _)).trans (Nat.mul_le_mul ?_ ih)
    exact (Nat.le_of_dvd (by positivity) (Rat.mul_den_dvd _ _)).trans
      (by rw [Rat.den_intCast,one_mul])

theorem rational_num {x : ℚ} {D B : ℕ} (hd : x.den ≤ D)
    (hb : |algebraMap ℚ ℝ x| ≤ (B:ℝ)) :
    x.num.natAbs ≤ D * B := by
  have he : (x.den:ℝ) * algebraMap ℚ ℝ x = (x.num:ℝ) := by
    simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℚ ℝ) x.den_mul_eq_num
  have hx : |(x.num:ℝ)| ≤ (D:ℝ)*B := by
    rw [← he,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ x.den)]
    exact mul_le_mul (by exact_mod_cast hd) hb (abs_nonneg _) (by positivity)
  rw [← Int.cast_abs,← Int.natCast_natAbs] at hx
  exact_mod_cast hx

theorem integer_height (ι : Type) [Fintype ι] (s : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (p : MvPolynomial ι ℚ), p.totalDegree ≤ s →
      ∀ R : ℕ, 1 ≤ R →
      (∀ x : ι → ℝ, (∀ i, ∃ n : ℕ, n ≤ s ∧ x i = n) →
        ∃ z : ℤ, p.eval₂ (algebraMap ℚ ℝ) x = z ∧ |(z:ℝ)| ≤ R) →
      PolySize s (C*R) p := by
  obtain ⟨Ω,hΩ,v,q,hv,hp⟩ := integer_interpolation ι s
  choose B hB using fun a => PolySize.bound (q a)
  let U := (∏ a, B a)+1
  let W := (∑ a, B a)+1
  refine ⟨U*W,by unfold U W; positivity,?_⟩
  intro p hd R hR h
  have hz (a : Ω) : ∃ z : ℤ, eval (v a) p = z ∧ |(z:ℝ)| ≤ R := by
    obtain ⟨z,hz,hb⟩ := h (algebraMap ℚ ℝ ∘ v a) (by
      intro i
      obtain ⟨n,hn,he⟩ := hv a i
      exact ⟨n,hn,by simp [he]⟩)
    exact ⟨z,(algebraMap ℚ ℝ).injective (by rw [eval₂_comp,hz,map_intCast]),hb⟩
  choose z he hb using hz
  have hc (m : ι →₀ ℕ) : p.coeff m = ∑ a, (z a:ℚ) * (q a).coeff m := by
    rw [hp p hd,coeff_sum]
    simp only [he,coeff_C_mul]
  have ht (m) : (p.coeff m).den ≤ U := by
    rw [hc]
    exact (rational_sum_den _ _ _).trans ((Finset.prod_le_prod fun a _ => (hB a).den m).trans
      (Nat.le_succ _))
  refine ⟨hd,fun m => ?_,fun m => (ht m).trans ?_⟩
  · rw [mul_assoc]
    refine rational_num (ht m) ?_
    rw [hc,map_sum,Nat.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ a, (B a:ℝ)*R := Finset.sum_le_sum fun a _ => by
        rw [map_mul,map_intCast,abs_mul,mul_comm]
        exact mul_le_mul ((hB a).coeff_abs m) (hb a) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ (∑ a, B a))) (by positivity)
  exact (Nat.le_mul_of_pos_right U (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ hR)

end SarnakK.PrimeTransfer
