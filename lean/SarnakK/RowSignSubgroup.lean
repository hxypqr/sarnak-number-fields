module

public import SarnakK.VonNeumann

/-!
# Translation projections over pairwise transverse finite subgroups
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Average over the coset x + H. -/
def subgroupMean (H : AddSubgroup G) (f : G → ℂ) (x : G) : ℂ :=
  𝔼 h : ↥H, f (x + h.val)

/-- Normalized squared norm of the projection onto coset-constant functions. -/
def subgroupEnergy (H : AddSubgroup G) (f : G → ℂ) : ℝ :=
  𝔼 x, ‖subgroupMean H f x‖ ^ 2

theorem subgroupMean_shift (H : AddSubgroup G) (f : G → ℂ) (x : G)
    {y : G} (hy : y ∈ H) : subgroupMean H f (x+y) = subgroupMean H f x := by
  refine Fintype.expect_equiv (Equiv.addLeft (⟨y,hy⟩ : H)) _ _ (fun z => ?_)
  simp only [Equiv.coe_addLeft, AddSubgroup.coe_add, add_assoc]

theorem subgroupMean_expect (H : AddSubgroup G) (f : G → ℂ) :
    (𝔼 x, subgroupMean H f x) = 𝔼 x, f x := by
  unfold subgroupMean
  rw [Finset.expect_comm]
  conv_rhs => rw [← Fintype.expect_const (ι := ↥H) (𝔼 x, f x)]
  exact Finset.expect_congr rfl fun h _ =>
    Fintype.expect_equiv (Equiv.addRight h.val) _ _ fun _ => rfl

theorem subgroupMean_top (f : G → ℂ) (x : G) :
    subgroupMean ⊤ f x = 𝔼 y, f y := by
  have hs (y : G) : subgroupMean ⊤ f y = subgroupMean ⊤ f x := by
    simpa using subgroupMean_shift ⊤ f x (y := y-x) (by simp)
  simpa only [hs,Fintype.expect_const] using subgroupMean_expect ⊤ f

theorem subgroupEnergy_top (f : G → ℂ) :
    subgroupEnergy ⊤ f = ‖𝔼 x, f x‖ ^ 2 := by
  simp only [subgroupEnergy,subgroupMean_top,Fintype.expect_const]

theorem subgroupMean_transverse {H K : AddSubgroup G} (h : H ⊔ K = ⊤) (f : G → ℂ) (x : G) :
    subgroupMean H (subgroupMean K f) x = 𝔼 y, f y := by
  have hs (y : G) : subgroupMean H (subgroupMean K f) y =
      subgroupMean H (subgroupMean K f) x := by
    obtain ⟨u,hu,v,hv,he⟩ := AddSubgroup.mem_sup.mp (show y-x ∈ H ⊔ K by simp [h])
    rw [show y = x + v + u by rw [add_assoc,add_comm v,he,add_sub_cancel],
      subgroupMean_shift H _ _ hu]
    refine Finset.expect_congr rfl fun t _ => ?_
    rw [add_right_comm,subgroupMean_shift K _ _ hv]
  have ht := subgroupMean_expect H (subgroupMean K f)
  rw [subgroupMean_expect K] at ht
  simpa only [hs,Fintype.expect_const] using ht

/-- The real part of the normalized complex pairing. -/
def cosetPair (f g : G → ℂ) : ℝ := (𝔼 x, f x * conj (g x)).re

section
omit [AddCommGroup G]

theorem cosetPair_symm (f g : G → ℂ) : cosetPair f g = cosetPair g f := by
  simp only [cosetPair,Complex.re_expect]
  apply Finset.expect_congr rfl
  intro x _
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem cosetPair_self (f : G → ℂ) : cosetPair f f = 𝔼 x, ‖f x‖ ^ 2 := by
  simp only [cosetPair,Complex.re_expect,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem cosetPair_pythagoras (f g : G → ℂ) :
    2 * cosetPair f g ≤ cosetPair f f + cosetPair g g := by
  have h : 0 ≤ cosetPair (f-g) (f-g) := by
    rw [cosetPair_self]
    exact Finset.expect_nonneg fun x _ => sq_nonneg _
  have he : cosetPair (f-g) (f-g) =
      cosetPair f f - cosetPair g f - (cosetPair f g - cosetPair g g) := by
    simp only [cosetPair,Pi.sub_apply,map_sub,sub_mul,mul_sub,Finset.expect_sub_distrib,
      Complex.sub_re]
  rw [he,cosetPair_symm g f] at h
  linarith

end

theorem cosetPair_shift {H : AddSubgroup G} (f g : G → ℂ)
    (hg : ∀ x : G, ∀ y ∈ H, g (x+y) = g x) :
    cosetPair f g = cosetPair (subgroupMean H f) g := by
  exact congrArg Complex.re
    (average_insert H.subtype f (fun x => conj (g x)) (fun x y => by
      rw [show H.subtype y = y.val from rfl, hg _ _ y.property]))

theorem cosetPair_subgroup (H : AddSubgroup G) (f : G → ℂ) :
    cosetPair f (subgroupMean H f) = subgroupEnergy H f := by
  rw [cosetPair_shift (H := H) _ _ (fun x _ hy => subgroupMean_shift H f x hy),
    cosetPair_self]
  rfl

theorem subgroupEnergy_diff (H : AddSubgroup G) (f : G → ℂ) :
    subgroupEnergy H f = 𝔼 h : ↥H, (𝔼 x, multiplicativeDiff f h.val x).re := by
  rw [← cosetPair_subgroup,cosetPair_symm,cosetPair]
  simp only [subgroupMean,Finset.expect_mul,multiplicativeDiff]
  rw [Finset.expect_comm,Complex.re_expect]

theorem subgroupEnergy_anti {H K : AddSubgroup G} (h : H ≤ K) (f : G → ℂ) :
    subgroupEnergy K f ≤ subgroupEnergy H f := by
  have he := cosetPair_pythagoras (subgroupMean H f) (subgroupMean K f)
  rw [← cosetPair_shift _ _ (fun x _ hy => subgroupMean_shift K f x (h hy)),
    cosetPair_subgroup,cosetPair_self,cosetPair_self] at he
  change 2 * subgroupEnergy K f ≤ subgroupEnergy H f + subgroupEnergy K f at he
  linarith

theorem cosetPair_transverse {H K : AddSubgroup G} (h : H ⊔ K = ⊤) (f : G → ℂ) :
    cosetPair (subgroupMean K f) (subgroupMean H f) = ‖𝔼 x, f x‖ ^ 2 := by
  rw [cosetPair_shift (H := H) _ _ (fun x _ hy => subgroupMean_shift H f x hy)]
  have ht : subgroupMean H (subgroupMean K f) = subgroupMean ⊤ f := by
    funext x
    rw [subgroupMean_transverse h,subgroupMean_top]
  rw [ht,cosetPair_symm,cosetPair_shift (H := ⊤) _ _
    (fun x _ hy => subgroupMean_shift ⊤ f x hy)]
  have hh : subgroupMean ⊤ (subgroupMean H f) = subgroupMean ⊤ f := by
    funext x
    rw [subgroupMean_top,subgroupMean_top,subgroupMean_expect]
  rw [hh,cosetPair_self]
  exact subgroupEnergy_top f

variable {ι : Type} [Fintype ι]

omit [AddCommGroup G] in
theorem cosetPair_sum (g : G → ℂ) (f : ι → G → ℂ) :
    cosetPair g (∑ i, f i) = ∑ i, cosetPair g (f i) := by
  simp only [cosetPair,Finset.sum_apply,map_sum,Finset.mul_sum,Finset.expect_sum_comm,
    Complex.re_sum]

/-- The centered coset projections have mutually orthogonal ranges. -/
theorem subgroupEnergy_bessel (H : ι → AddSubgroup G)
    (ht : Pairwise fun i j => H i ⊔ H j = ⊤) (f : G → ℂ) :
    (∑ i, (subgroupEnergy (H i) f - ‖𝔼 x, f x‖ ^ 2)) ≤ 𝔼 x, ‖f x‖ ^ 2 := by
  let F (i : ι) := subgroupMean (H i) f - subgroupMean ⊤ f
  have hf (i : ι) : cosetPair f (F i) = subgroupEnergy (H i) f - ‖𝔼 x, f x‖ ^ 2 := by
    rw [← subgroupEnergy_top,← cosetPair_subgroup,← cosetPair_subgroup]
    simp only [F,cosetPair,Pi.sub_apply,map_sub,mul_sub,Finset.expect_sub_distrib,
      Complex.sub_re]
  have hff (i j : ι) : cosetPair (F i) (F j) =
      cosetPair (subgroupMean (H i) f) (subgroupMean (H j) f) - ‖𝔼 x, f x‖ ^ 2 := by
    have he : cosetPair (F i) (F j) =
        cosetPair (subgroupMean (H i) f) (subgroupMean (H j) f) -
        cosetPair (subgroupMean ⊤ f) (subgroupMean (H j) f) -
        (cosetPair (subgroupMean (H i) f) (subgroupMean ⊤ f) -
          cosetPair (subgroupMean ⊤ f) (subgroupMean ⊤ f)) := by
      simp only [F,cosetPair,Pi.sub_apply,map_sub,sub_mul,mul_sub,Finset.expect_sub_distrib,
        Complex.sub_re]
    rw [he,cosetPair_transverse (H := H j) (K := ⊤) (by simp),
      cosetPair_transverse (H := ⊤) (K := H i) (by simp),
      cosetPair_transverse (H := ⊤) (K := ⊤) (by simp),sub_self,sub_zero]
  have hd (i : ι) : cosetPair (F i) (∑ j, F j) =
      subgroupEnergy (H i) f - ‖𝔼 x, f x‖ ^ 2 := by
    rw [cosetPair_sum,Finset.sum_eq_single i]
    · rw [hff,cosetPair_self]
      rfl
    · intro j _ hji
      rw [hff,cosetPair_transverse (ht hji),sub_self]
    · simp
  have he := cosetPair_pythagoras f (∑ i, F i)
  rw [cosetPair_sum,cosetPair_sum,cosetPair_self] at he
  simp only [hf,cosetPair_symm (∑ i, F i),hd] at he
  linarith

theorem subgroupEnergy_average [Nonempty ι] (H : ι → AddSubgroup G)
    (ht : Pairwise fun i j => H i ⊔ H j = ⊤) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i, subgroupEnergy (H i) f) ≤ ‖𝔼 x, f x‖ ^ 2 + 1 / (Fintype.card ι : ℝ) := by
  have h := subgroupEnergy_bessel H ht f
  have h₁ : (𝔼 x, ‖f x‖ ^ 2) ≤ 1 := by
    simpa only [Fintype.expect_const,one_pow] using
      (Finset.expect_le_expect (s := Finset.univ)
        (fun x _ => pow_le_pow_left₀ (norm_nonneg (f x)) (hf x) 2))
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ hcard,add_mul,
    div_mul_cancel₀ _ hcard.ne']
  linarith

end SarnakK
