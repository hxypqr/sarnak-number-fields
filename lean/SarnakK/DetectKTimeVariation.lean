module

public import SarnakK.DetectKFrozen

/-! # Uniform variation within a single progression -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


variable {ψ : X.G → ℂ} {m : ℤ}

theorem Stage.variation (T : Stage A L B g) (h : Control A B) (hg : X.ExactGrid)
    (hs : CentralSignal A L g ψ m) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B^periodCost s ∧
      ∀ a t, PositiveBox e L a → PositiveBox e L t → reduceMod K q a = reduceMod K q t →
        ‖ψ (g t)-T.frozen ψ a (T.f t)‖ ≤
          (B:ℝ)^timeCost s * (‖rawTime e t - rawTime e a‖/L) := by
  obtain ⟨q,hq,hq',hh⟩ := T.periodic.freeze h hg
  refine ⟨q,hq,hq',?_⟩
  intro a t ha ht he
  have hw := hs.lattice (T.ε t*T.f t*T.γ a) _ (hh _ _ he)
  rw [mul_assoc (T.ε t*T.f t),mul_inv_cancel_left] at hw
  rw [T.recover,hw,frozen]
  refine (hs.lip _ _).trans ?_
  rw [show T.ε t*T.f t*T.γ a*(T.ε a*T.f t*T.γ a)⁻¹ = T.ε t*(T.ε a)⁻¹ by group]
  have hu := h.relative (T.smooth.norm _ ht) (T.smooth.norm _ ha)
  refine (mul_le_mul (Nat.cast_le.mpr h.height) hu (norm_nonneg _) (by positivity)).trans ?_
  rw [timeCost,pow_succ (B:ℝ) (1+relativeCost s),pow_add (B:ℝ) 1 (relativeCost s),pow_one]
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (T.smooth.lip _ ht _ ha) (by positivity)) (by positivity)

theorem site_congr (a t : 𝓞 K) (q : ℕ) : reduceMod K q a = reduceMod K q (Weyl.site a q t) := by
  have hm : reduceMod K q (q:𝓞 K) = 0 := class_prime (q:𝓞 K)
  rw [Weyl.site,nsmul_eq_mul,map_add,map_mul,hm,zero_mul,add_zero]

theorem site_diff (a t : 𝓞 K) (q : ℕ) (ht : PositiveBox e d t) :
    ‖rawTime e (Weyl.site a q t) - rawTime e a‖ ≤ (q:ℝ)*d := by
  rw [Weyl.site,map_add,add_sub_cancel_left,map_nsmul]
  exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left ht.raw (Nat.cast_nonneg _))

theorem site_box {a t : 𝓞 K} {q N : ℕ} (ha : PositiveBox e (L-q*N) a)
    (ht : PositiveBox e N t) (hb : q*N ≤ L) :
    PositiveBox e L (Weyl.site a q t) := by
  intro i
  rw [Weyl.site,map_add,map_nsmul,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]
  obtain ⟨ha₁,ha₂⟩ := ha i
  obtain ⟨ht₁,ht₂⟩ := ht i
  rw [Nat.cast_sub hb,Nat.cast_mul] at ha₂
  have h' := mul_le_mul_of_nonneg_left ht₂ (Int.natCast_nonneg q)
  exact ⟨by positivity,by linarith⟩

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
