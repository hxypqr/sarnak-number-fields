module

public import SarnakK.CharBridgeModes

/-!
# Dilation by a fixed nonzero algebraic integer

The angular expansion can be read directly on the fibre over (a)J.
Consequently the same radial derivatives and the same Hecke family
work for every multiplier a. Only the radial scale changes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField MeasureTheory Set SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {q : Ideal (𝓞 K)} {χ : HeckeCharacter K}
    {F : 𝓞 K → ℂ} {a : 𝓞 K}

def pullWeight (a : 𝓞 K) (F : 𝓞 K → ℂ) (x : 𝓞 K) :=
  idealSign (Ideal.span {a}) * F (a*x)

theorem EigenRay.pull (h : EigenRay q χ F) (ha : a ≠ 0) :
    EigenRay q χ (pullWeight a F) := by
  refine ⟨?_,h.unitValue,?_⟩
  · intro x hx
    rw [pullWeight,norm_mul,norm_idealSign,one_mul]
    exact h.norm _ (mul_ne_zero ha hx)
  · intro x y hx hy hc
    rw [pullWeight,mul_left_comm a x y,h.mul x _ hx (mul_ne_zero ha hy) hc,pullWeight,
      mul_left_comm]

theorem EigenRay.signal_mul (h : EigenRay q χ F) (ha : a ≠ 0)
    (f : ℝ → ℂ) (X : ℝ) (J : Ideal (𝓞 K)) :
    idealSignal F f X (Ideal.span {a} * J) =
      idealSignal (pullWeight a F) f (X / Ideal.absNorm (Ideal.span {a})) J := by
  let A := Ideal.span {a}
  have hA : A ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  by_cases hj : J = ⊥
  · simp [hj,idealSignal,onIdeal]
  have hAJ : A * J ≠ ⊥ := mul_ne_zero hA hj
  have hf : idealSign A * onIdeal F (A*J) = onIdeal (pullWeight a F) J := by
    by_cases hp : J.IsPrincipal
    · have he : A*J = Ideal.span {a * genIdeal J} := by
        conv_lhs => rw [genIdeal_eq hp]
        unfold A
        rw [Ideal.span_singleton_mul_span_singleton]
      rw [he,h.on_span (mul_ne_zero ha (genIdeal_ne hp hj)),onIdeal,
        ite_eq_left (And.intro hp hj)]
      rfl
    have hc : classOfIdeal A = 1 :=
      (classOfIdeal_iff hA).mpr (by rw [Submodule.isPrincipal_iff]; exact ⟨a,rfl⟩)
    have hn : ¬(A * J).IsPrincipal := by
      rw [← classOfIdeal_iff hAJ,classOfIdeal_mul hA hj,hc,one_mul,classOfIdeal_iff hj]
      exact hp
    simp [onIdeal,hn,hp]
  change idealSignal F f X (A*J) = idealSignal (pullWeight a F) f (X / Ideal.absNorm A) J
  rw [idealSignal,idealSignal,idealSign_mul hA hj,← hf,map_mul,Nat.cast_mul,
    div_div_eq_mul_div,mul_comm (Ideal.absNorm A : ℝ)]
  ring

theorem elementSum_mul (ha : a ≠ 0) (g : 𝓞 K → ℂ) (J : Ideal (𝓞 K)) :
    elementSum (fun y => g (a*y)) J = elementSum g (Ideal.span {a} * J) := by
  let A := Ideal.span {a}
  have hA : A ≠ 0 := mt Ideal.span_singleton_eq_bot.mp ha
  have hi : Function.Injective (fun y => a*y) := fun _ _ he => mul_left_cancel₀ ha he
  let S := {x : 𝓞 K | Ideal.span {x} = A * J}
  have hs : Function.support (S.indicator g) ⊆ Set.range (fun y => a*y) := by
    intro x hx
    have hmem : x ∈ S := Set.support_indicator_subset hx
    have he : Ideal.span {x} = A * J := hmem
    have hd : A ∣ Ideal.span {x} := he.symm ▸ dvd_mul_right A J
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp
      (Ideal.dvd_iff_le.mp hd))
    exact ⟨y,hy.symm⟩
  unfold elementSum
  rw [tsum_subtype {y : 𝓞 K | Ideal.span {y} = J} (fun y => g (a*y)),
    tsum_subtype S g,← hi.tsum_eq hs]
  refine tsum_congr (fun y => ?_)
  have he : Ideal.span {a*y} = A * J ↔ Ideal.span {y} = J := by
    rw [← Ideal.span_singleton_mul_span_singleton]
    exact mul_right_inj' hA
  simp only [Set.indicator,Set.mem_ofPred_eq,S,he]

end SarnakK.Hecke
