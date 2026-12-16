module

public import SarnakK.HeckeBridgePolynomial
public import SarnakK.SignBridgeHorizontal

/-!
# Uniform interpolation on the real unit cube

Sample the polynomial on a fixed product grid, then split the injective
evaluation map linearly. All reconstruction polynomials depend only on the
dimension and degree.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open MvPolynomial
open scoped Classical

theorem unit_nodes (s : ℕ) :
    ∃ S : Finset ℝ, s < S.card ∧ ∀ t ∈ S, |t| ≤ 1 := by
  let f (n : ℕ) := (n:ℝ)/((s:ℝ)+1)
  have hp : 0 < (s:ℝ)+1 := by positivity
  have hi : Function.Injective f := by
    intro a b hab
    exact Nat.cast_injective (div_left_inj' hp.ne' |>.mp hab)
  refine ⟨(Finset.range (s+1)).image f,by simp [Finset.card_image_of_injective _ hi],?_⟩
  intro t ht
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ht
  have hlt : (n:ℝ) < (s:ℝ)+1 := by exact_mod_cast Finset.mem_range.mp hn
  rw [show f n = (n:ℝ)/((s:ℝ)+1) from rfl,abs_of_nonneg (by positivity)]
  exact (div_le_one hp).mpr hlt.le

theorem unit_interpolation_degree (ι : Type) [Fintype ι] (s : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (v : Ω → ι → ℝ) (q : Ω → MvPolynomial ι ℝ),
      (∀ a, ‖v a‖ ≤ 1) ∧ (∀ a, (q a).totalDegree ≤ s) ∧ ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ s →
      p = ∑ a, C (eval (v a) p) * q a := by
  obtain ⟨S,hs,hS⟩ := unit_nodes s
  let Ω := ι → ↥S
  let v (a : Ω) (i : ι) : ℝ := (a i).val
  let V := restrictTotalDegree ι ℝ s
  let L : V →ₗ[ℝ] (Ω → ℝ) := {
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
  refine ⟨Ω,inferInstance,v,fun a => g (Pi.single a 1),?_,?_,?_⟩
  · intro a
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_eq_abs]; exact hS _ (a i).property
  · intro a
    exact (mem_restrictTotalDegree ι s _).mp (G (Pi.single a 1)).property
  intro p hp
  let u : V := ⟨p,(mem_restrictTotalDegree ι s p).mpr hp⟩
  have hgu : g (L u) = p := congrArg Subtype.val (LinearMap.congr_fun hG u)
  have hsum : L u = ∑ a, eval (v a) p • (Pi.single a 1 : Ω → ℝ) := by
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

theorem unit_interpolation (ι : Type) [Fintype ι] (s : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (v : Ω → ι → ℝ) (q : Ω → MvPolynomial ι ℝ),
      (∀ a, ‖v a‖ ≤ 1) ∧ ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ s →
      p = ∑ a, C (eval (v a) p) * q a := by
  obtain ⟨Ω,hΩ,v,q,hv,_,hp⟩ := unit_interpolation_degree ι s
  exact ⟨Ω,hΩ,v,q,hv,hp⟩

theorem unit_polynomial_lip (ι : Type) [Fintype ι] (s : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ s →
      ∀ B : ℝ, 0 ≤ B → (∀ x : ι → ℝ, ‖x‖ ≤ 1 → |eval x p| ≤ B) →
      ∀ x y : ι → ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      |eval x p - eval y p| ≤ A * B * ‖x-y‖ := by
  obtain ⟨Ω,hΩ,v,q,hv,hq⟩ := unit_interpolation ι s
  choose a ha d hd using fun j => Malcev.polynomial_modulus (q j)
  have hh := Finset.sum_nonneg (s := Finset.univ) (fun j _ => ha j)
  refine ⟨(∑ j, a j)+1,by positivity,?_⟩
  intro p hp B hB h x y hx hy
  have he (u : ι → ℝ) : eval u p = ∑ j, eval (v j) p * eval u (q j) := by
    simpa only [map_sum,map_mul,eval_C] using congrArg (eval u) (hq p hp)
  rw [he x,he y,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, a j * B * ‖x-y‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := (hd j le_rfl x y hx hy).2
      rw [Real.norm_eq_abs,one_pow,mul_one] at hj
      rw [← mul_sub,abs_mul,mul_comm (a j),mul_assoc]
      exact mul_le_mul (h _ (hv j)) hj (abs_nonneg _) hB
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      gcongr
      exact le_add_of_nonneg_right zero_le_one

end SarnakK.Horizontal
