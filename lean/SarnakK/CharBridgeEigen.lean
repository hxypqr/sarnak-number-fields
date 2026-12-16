module

public import SarnakK.CharBridgeCompare

/-! # Scalar factor on a fixed noninvertible part of a residue class -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {q B I J : Ideal (𝓞 K)} {χ : HeckeCharacter K} {F : 𝓞 K → ℂ}

structure EigenRay (q : Ideal (𝓞 K)) (χ : HeckeCharacter K) (F : 𝓞 K → ℂ) : Prop where
  norm : ∀ x, x ≠ 0 → ‖F x‖ ≤ 1
  unitValue : ∀ x : 𝓞 K, x ≠ 0 → IsCoprime (Ideal.span {x}) q →
    ‖coeff χ (Ideal.span {x})‖ = 1
  mul : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → IsCoprime (Ideal.span {x}) q →
    F (x*y) = coeff χ (Ideal.span {x}) * F y

def genIdeal (I : Ideal (𝓞 K)) : 𝓞 K :=
  if h : ∃ x, I = Ideal.span {x} then h.choose else 0

omit [NumberField K] in
theorem genIdeal_eq (hi : I.IsPrincipal) : I = Ideal.span {genIdeal I} := by
  have h : ∃ x, I = Ideal.span {x} := by rw [Submodule.isPrincipal_iff] at hi; exact hi
  rw [genIdeal,dite_eq_left h]
  exact h.choose_spec

omit [NumberField K] in
theorem genIdeal_ne (hi : I.IsPrincipal) (h : I ≠ ⊥) : genIdeal I ≠ 0 :=
  fun he => h ((genIdeal_eq hi).trans (Ideal.span_singleton_eq_bot.mpr he))

def onIdeal (F : 𝓞 K → ℂ) (I : Ideal (𝓞 K)) :=
  if I.IsPrincipal ∧ I ≠ ⊥ then F (genIdeal I) else 0

theorem EigenRay.on_span (h : EigenRay q χ F) {x : 𝓞 K} (hx : x ≠ 0) :
    onIdeal F (Ideal.span {x}) = F x := by
  let I := Ideal.span {x}
  have hi : I.IsPrincipal := by rw [Submodule.isPrincipal_iff]; exact ⟨x,rfl⟩
  have hn : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (show Ideal.span {x} = Ideal.span {genIdeal I} from genIdeal_eq hi)
  have hs : Ideal.span {(u : 𝓞 K)} = ⊤ := Ideal.span_singleton_eq_top.mpr u.isUnit
  have hc : IsCoprime (Ideal.span {(u : 𝓞 K)}) q :=
    Ideal.isCoprime_iff_sup_eq.mpr (by rw [hs,top_sup_eq])
  change onIdeal F I = _
  rw [onIdeal,ite_eq_left (And.intro hi hn),← hu,mul_comm,h.mul _ _ u.ne_zero hx hc,hs,
    coeff_top,one_mul]

theorem EigenRay.coeff_unit (h : EigenRay q χ F) (hi : I ≠ ⊥) (hc : IsCoprime I q) :
    ‖coeff χ I‖ = 1 := by
  obtain ⟨x,hx,⟨L,hL⟩,hu⟩ := choose_coprime hi hc
  have hh := h.unitValue x hx hu
  rw [hL,coeff_mul,norm_mul] at hh
  exact le_antisymm (coeff_norm_le_one χ I)
    (hh.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) (coeff_norm_le_one χ L)))

theorem EigenRay.compare (h : EigenRay q χ F) (hb : B ≠ ⊥) (hi : I ≠ ⊥) (hj : J ≠ ⊥)
    (hI : IsCoprime I q) (hJ : IsCoprime J q) {m n : 𝓞 K}
    (hm : B * I = Ideal.span {m}) (hn : B * J = Ideal.span {n}) :
    F n * coeff χ I = F m * coeff χ J := by
  obtain ⟨x,z,hx,hz,hxc,hzc,he,hc⟩ := compare_generators hb hi hj hI hJ hm hn
  have hxn : coeff χ (Ideal.span {x}) ≠ 0 :=
    norm_pos_iff.mp (by rw [h.unitValue x hx hxc]; norm_num)
  have hm' : m ≠ 0 := fun ht => mul_ne_zero hb hi (hm.trans (Ideal.span_singleton_eq_bot.mpr ht))
  have hn' : n ≠ 0 := fun ht => mul_ne_zero hb hj (hn.trans (Ideal.span_singleton_eq_bot.mpr ht))
  apply mul_left_cancel₀ hxn
  rw [← mul_assoc,← h.mul x n hx hn' hxc,he,h.mul z m hz hm' hzc]
  rw [mul_comm (coeff χ (Ideal.span {z})),mul_assoc,← coeff_mul,← hc,coeff_mul]
  ring

theorem EigenRay.scalar (h : EigenRay q χ F) (hb : B ≠ ⊥) :
    ∃ a : ℂ, ‖a‖ ≤ 1 ∧ ∀ J : Ideal (𝓞 K), J ≠ ⊥ → IsCoprime J q →
      onIdeal F (B*J) = if classOfIdeal J = (classOfIdeal B)⁻¹ then a * coeff χ J else 0 := by
  by_cases he : ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I q ∧ (B*I).IsPrincipal
  · obtain ⟨I,hi,hI,hp⟩ := he
    let m := genIdeal (B*I)
    have hn := h.coeff_unit hi hI
    have hne : coeff χ I ≠ 0 := norm_pos_iff.mp (by rw [hn]; norm_num)
    refine ⟨F m / coeff χ I,?_,?_⟩
    · rw [norm_div,hn,div_one]
      exact h.norm m (genIdeal_ne hp (mul_ne_zero hb hi))
    intro J hj hJ
    rw [classOfIdeal_eq_inv hb hj,onIdeal]
    by_cases ht : (B*J).IsPrincipal
    · rw [ite_eq_left (And.intro ht (show B*J ≠ ⊥ from mul_ne_zero hb hj)),ite_eq_left ht,
        div_mul_eq_mul_div,eq_div_iff hne]
      exact h.compare hb hi hj hI hJ (genIdeal_eq hp) (genIdeal_eq ht)
    · simp [ht]
  · refine ⟨0,by simp,?_⟩
    intro J hj hJ
    have hn : ¬ (B*J).IsPrincipal := fun ht => he ⟨J,hj,hJ,ht⟩
    simp [onIdeal,hn]

end SarnakK.Hecke
