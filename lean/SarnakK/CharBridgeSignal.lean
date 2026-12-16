module

public import SarnakK.CharBridgeEigen
public import SarnakK.CharBridgeGeometric

/-! # Reindexing a sum over principal ideals by the supported part -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {q : Ideal (𝓞 K)} {χ : HeckeCharacter K}
variable {F : 𝓞 K → ℂ} {f : ℝ → ℂ} {X R : ℝ}

def idealSignal (F : 𝓞 K → ℂ) (f : ℝ → ℂ) (X : ℝ) (A : Ideal (𝓞 K)) : ℂ :=
  idealSign A * onIdeal F A * f ((Ideal.absNorm A : ℝ) / X)

theorem idealSignal_summable (F : 𝓞 K → ℂ) (hX : 0 < X) (hs : ∀ x, f x ≠ 0 → x ≤ R) :
    Summable (idealSignal F f X) := by
  let e := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌈R*X⌉₊
  refine summable_of_ne_finset_zero (s := e.toFinset) ?_
  intro A hA
  have h : f ((Ideal.absNorm A : ℝ) / X) = 0 := by
    by_contra hn
    exact hA (e.mem_toFinset.mpr
      (Nat.cast_le.mp (((div_le_iff₀ hX).mp (hs _ hn)).trans (Nat.le_ceil _))))
  rw [idealSignal,h,mul_zero]

theorem SmoothPart.norm_pos (B : SmoothPart q) : 0 < (Ideal.absNorm B.val : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp B.property.1))

theorem idealSign_mul {A J : Ideal (𝓞 K)} (hA : A ≠ ⊥) (hJ : J ≠ ⊥) :
    idealSign (A*J) = idealSign A * idealSign J := by
  rw [idealSign,UniqueFactorizationMonoid.normalizedFactors_mul hA hJ,
    Multiset.card_add,pow_add]
  rfl

theorem EigenRay.signal_part (h : EigenRay q χ F) (B : SmoothPart q)
    (f : ℝ → ℂ) (X : ℝ) (hs : Summable (signedClass q (classOfIdeal B.val)⁻¹ χ f
      (X / Ideal.absNorm B.val))) :
    ‖∑' A : (smoothPart q) ⁻¹' {B}, idealSignal F f X A.val‖ ≤
      ‖∑' J, signedClass q (classOfIdeal B.val)⁻¹ χ f (X / Ideal.absNorm B.val) J‖ := by
  let g := fun A : Ideal (𝓞 K) =>
    if smoothPart q A = B then idealSignal F f X A else 0
  obtain ⟨a,ha,he⟩ := h.scalar B.property.1
  have hi : Function.Injective (fun J : Ideal (𝓞 K) => B.val * J) :=
    fun _ _ e => mul_left_cancel₀ B.property.1 e
  have hg : HasSum g ((idealSign B.val * a) *
      ∑' J, signedClass q (classOfIdeal B.val)⁻¹ χ f (X / Ideal.absNorm B.val) J) := by
    refine (hi.hasSum_iff (f := g) ?_).mp ?_
    · intro A hA
      by_cases hz : A = ⊥
      · simp [g,hz,idealSignal,onIdeal]
      have hn : smoothPart q A ≠ B := by
        intro ht
        obtain ⟨J,_,hJ⟩ := (smoothPart_eq hz B).mp ht
        exact hA ⟨J,hJ.symm⟩
      exact ite_eq_right hn
    · refine (hs.hasSum.mul_left _).congr_fun ?_
      intro J
      rw [Function.comp_apply]
      by_cases hj : J = ⊥
      · simp [g,hj,idealSignal,onIdeal,signedClass,smoothSigned,coeff]
      have hn : B.val * J ≠ ⊥ := mul_ne_zero B.property.1 hj
      have hp : smoothPart q (B.val * J) = B ↔ IsCoprime J q := by
        rw [smoothPart_eq hn B]
        exact ⟨fun ⟨I,hI,e⟩ => hi e ▸ hI,fun hJ => ⟨J,hJ,rfl⟩⟩
      by_cases hc : IsCoprime J q
      · simp only [g,ite_eq_left (hp.mpr hc),idealSignal,he J hj hc,
          idealSign_mul B.property.1 hj,signedClass,hc,and_true,smoothSigned,
          map_mul,Nat.cast_mul,div_div_eq_mul_div, mul_comm (Ideal.absNorm B.val : ℝ)]
        split <;> ring
      · simp [g,hp,hc,signedClass]
  have hsum : (∑' A : (smoothPart q) ⁻¹' {B}, idealSignal F f X A.val) = ∑' A, g A := by
    rw [tsum_subtype]
    simp [g,Set.indicator]
  rw [hsum,hg.tsum_eq,norm_mul,norm_mul,norm_idealSign,one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ha

end SarnakK.Hecke
