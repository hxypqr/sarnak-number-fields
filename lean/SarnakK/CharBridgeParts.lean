module

public import SarnakK.CharBridgeModulus

/-!
# Separating the entire part of an ideal supported on a modulus

Only the complementary ideal needs to be coprime to the modulus.
Nothing requires the supported factor itself to be principal.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {q : Ideal (𝓞 K)}

def supportedBy (q B : Ideal (𝓞 K)) : Prop :=
  B ≠ ⊥ ∧ ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ B → p.asIdeal ∣ q

abbrev SmoothPart (q : Ideal (𝓞 K)) := {B : Ideal (𝓞 K) // supportedBy q B}

theorem supported_one (q : Ideal (𝓞 K)) : supportedBy q 1 := by
  refine ⟨one_ne_zero,fun p hp => ?_⟩
  exact (p.prime.not_isUnit (isUnit_of_dvd_one hp)).elim

instance (q : Ideal (𝓞 K)) : Nonempty (SmoothPart q) := ⟨⟨1,supported_one q⟩⟩

theorem SmoothPart.coprime (B : SmoothPart q) {J : Ideal (𝓞 K)} (hJ : IsCoprime J q) :
    IsCoprime J B.val := by
  refine (ramifiedSet_iff B.property.1 J).mp ?_
  intro p hp hd
  have h := B.property.2 p ((mem_ramifiedSet B.property.1 p).mp hp)
  have hl := sup_le (Ideal.dvd_iff_le.mp hd) (Ideal.dvd_iff_le.mp h)
  rw [Ideal.isCoprime_iff_sup_eq.mp hJ] at hl
  exact p.isPrime.ne_top (top_le_iff.mp hl)

theorem SmoothPart.unique (B C : SmoothPart q) {I J : Ideal (𝓞 K)} (hI : IsCoprime I q)
    (hJ : IsCoprime J q) (h : B.val * I = C.val * J) : B = C := by
  apply Subtype.ext
  apply le_antisymm
  · apply Ideal.dvd_iff_le.mp
    exact (C.coprime hI).symm.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right _ _)
  · apply Ideal.dvd_iff_le.mp
    exact (B.coprime hJ).symm.dvd_of_dvd_mul_right (h ▸ dvd_mul_right _ _)

theorem exists_smoothPart (q : Ideal (𝓞 K)) (A : Ideal (𝓞 K)) :
    A ≠ ⊥ → ∃ B : SmoothPart q, ∃ J : Ideal (𝓞 K), IsCoprime J q ∧ A = B.val * J := by
  refine induction_on_prime A ?_ ?_ ?_
  · exact fun h => (h rfl).elim
  · intro u hu _
    obtain rfl : u = ⊤ := by simpa using hu
    refine ⟨⟨1,supported_one q⟩,⊤,Ideal.isCoprime_iff_sup_eq.mpr (by simp),?_⟩
    exact (one_mul _).symm
  · intro L p hL hp ih _
    obtain ⟨B,J,hJ,rfl⟩ := ih hL
    by_cases hd : p ∣ q
    · have hb : supportedBy q (p * B.val) := by
        refine ⟨mul_ne_zero hp.ne_zero B.property.1,?_⟩
        intro r hr
        rcases r.prime.dvd_or_dvd hr with he | he
        · exact dvd_trans he hd
        · exact B.property.2 r he
      exact ⟨⟨_,hb⟩,J,hJ,(mul_assoc _ _ _).symm⟩
    · have hc : IsCoprime p q := by
        have hm := (Ideal.isPrime_of_prime hp).isMaximal_of_ne_bot hp.ne_zero
        apply Ideal.isCoprime_iff_sup_eq.mpr
        by_contra hn
        have he := hm.eq_of_le hn (le_sup_left : p ≤ p ⊔ q)
        exact hd (Ideal.dvd_iff_le.mpr (he.symm ▸ le_sup_right))
      exact ⟨B,p*J,hc.mul_left hJ,mul_left_comm _ _ _⟩

def smoothPart (q A : Ideal (𝓞 K)) : SmoothPart q :=
  if h : A = ⊥ then ⟨1,supported_one q⟩ else (exists_smoothPart q A h).choose

theorem smoothPart_eq {A : Ideal (𝓞 K)} (hA : A ≠ ⊥) (B : SmoothPart q) :
    smoothPart q A = B ↔ ∃ J, IsCoprime J q ∧ A = B.val * J := by
  have hs : ∃ I, IsCoprime I q ∧ A = (smoothPart q A).val * I := by
    rw [smoothPart,dite_eq_right hA]
    exact (exists_smoothPart q A hA).choose_spec
  refine ⟨fun he => he ▸ hs,?_⟩
  obtain ⟨I,hI,h⟩ := hs
  rintro ⟨J,hJ,h'⟩
  exact SmoothPart.unique _ _ hI hJ (h.symm.trans h')

end SarnakK.Hecke
