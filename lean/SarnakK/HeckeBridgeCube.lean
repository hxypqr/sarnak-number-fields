module

public import SarnakK.Transversal
public import SarnakK.HarmonicDilation

/-!
# Aligned integral boxes and their annular index set

A complete set of residues in a coordinate cube tiles the ring exactly.
The index set in a doubled annulus has positive lower density, witnessed
by a single translated cube near the positive real diagonal.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem split_cube (e : Coordinates K) {h : ℕ} (hh : 0 < h) (n : 𝓞 K) :
    ∃ y : 𝓞 K, ∃ v : ↥(cube e h), (h : 𝓞 K)*y + v.val = n := by
  obtain ⟨v,hv⟩ := (cube_reduction_bijective e hh).2 (reduceMod K h n)
  have hm : n - v.val ∈ Ideal.span {(h : 𝓞 K)} := Ideal.Quotient.eq.mp hv.symm
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hm
  exact ⟨y,v,by rw [← hy,sub_add_cancel]⟩

theorem cube_tiling_inj (e : Coordinates K) {h : ℕ} (hh : 0 < h)
    (S : Finset (𝓞 K)) :
    Function.Injective (fun i : ↥S × ↥(cube e h) => (h : 𝓞 K)*i.1.val + i.2.val) := by
  rintro ⟨x,v⟩ ⟨y,w⟩ (he : (h : 𝓞 K)*x.val + v.val = (h : 𝓞 K)*y.val + w.val)
  have hv : v = w := by
    apply (cube_reduction_bijective e hh).1
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨y.val-x.val,?_⟩
    rw [mul_sub]
    linear_combination he
  subst w
  have hh' : (h : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ hh' (add_right_cancel he))) rfl

theorem cube_embedding_cap (e : Coordinates K) :
    ∃ B : ℝ, 0 < B ∧ ∀ h : ℕ, ∀ v ∈ cube e h, ∀ φ : K →+* ℂ,
      ‖φ (v : K)‖ ≤ B * h := by
  let f := ((canonicalEmbedding K).comp (algebraMap (𝓞 K) K)).toAddMonoidHom
  let u (j : Fin dK) := e.symm (Pi.single j 1)
  let b := ∑ j, ‖f (u j)‖
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨b+1,by positivity,?_⟩
  intro h v hv φ
  have he : v = ∑ j, (e v j) • u j := by
    apply e.injective
    funext i
    simp only [map_sum,map_zsmul,Finset.sum_apply,u,AddEquiv.apply_symm_apply,
      Pi.smul_apply,Pi.single_apply,smul_ite,smul_zero]
    simp
  refine (norm_le_pi_norm (f v) φ).trans ?_
  calc
    ‖f v‖ = ‖∑ j, (e v j) • f (u j)‖ := by
      conv_lhs => rw [he,map_sum]
      simp only [map_zsmul]
    _ ≤ ∑ j, ‖(e v j) • f (u j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖f (u j)‖ * (h : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_zsmul ℝ,mul_comm,Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      obtain ⟨h₁,h₂⟩ := (mem_cube_coords e _ _).mp hv j
      rw [abs_of_nonneg (by exact_mod_cast h₁ : 0 ≤ (e v j : ℝ))]
      exact_mod_cast h₂.le
    _ = b * (h : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem thick_annulus (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c * X ^ dK ≤ (annulus K (2*L) X).card := by
  obtain ⟨B,hB,h⟩ := cube_embedding_cap e
  let a := (4*B)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨(a/2)^dK,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ),eventually_ge_atTop (2/a)] with X hX hx
  let k := ⌊a*X⌋₊
  let m := ⌊X⌋₊
  have hX' : 0 < X := by linarith
  have hk : a/2*X ≤ (k : ℝ) := by
    have hu : a*X < (k : ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hu,(div_le_iff₀ ha).mp hx]
  have hc : (cube e k).card ≤ (annulus K (2*L) X).card := by
    refine Finset.card_le_card_of_injOn (fun v => (m : 𝓞 K) + v) ?_ (add_right_injective _).injOn
    intro v hv
    apply mem_annulus.mpr
    intro φ
    have hv' : ‖φ (v : K)‖ ≤ X / 4 := by
      refine (h k v hv φ).trans ((mul_le_mul_of_nonneg_left
        (Nat.floor_le (show 0 ≤ a*X by positivity)) hB.le).trans_eq ?_)
      unfold a
      field_simp
    change X/(2*L) ≤ ‖φ (((m : 𝓞 K)+v : 𝓞 K) : K)‖ ∧
      ‖φ (((m : 𝓞 K)+v : 𝓞 K) : K)‖ ≤ 2*L*X
    simp only [map_add,map_natCast]
    constructor
    · have hd := norm_sub_le ((m : ℂ) + φ (v : K)) (φ (v : K))
      rw [add_sub_cancel_right,Complex.norm_natCast] at hd
      have hm : X < (m : ℝ)+1 := Nat.lt_floor_add_one _
      have hl := div_le_div_of_nonneg_left hX'.le (by norm_num : (0:ℝ)<2)
        (show 2 ≤ 2*L by linarith)
      linarith only [hl,hX,hm,hd,hv']
    · refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_natCast]
      have hm : (m : ℝ) ≤ X := Nat.floor_le hX'.le
      linarith only [hm,hv',hX,le_mul_of_one_le_left hX'.le hL.le]
  rw [card_cube] at hc
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hk dK).trans (by exact_mod_cast hc)

end SarnakK.PrimeTransfer
