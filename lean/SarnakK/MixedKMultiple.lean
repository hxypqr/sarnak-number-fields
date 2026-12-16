module

public import SarnakK.MixedKRaw

/-!
# Compatibility with a common multiple of the original denominator
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open SimLift
open scoped Classical BigOperators

variable {ι : Type} {r s : ℕ} {f : (ι → ℝ) → ℝ}

theorem IntFn.nat_mul (h : IntFn s f) (d : ℕ) :
    IntFn s (fun u => (d:ℝ)*f u) := by
  simpa only [zero_add,Int.cast_natCast] using (IntFn.const 0 (d:ℤ)).mul h

theorem amplify_twice (d b : ℕ) (g : (Fin r → ℝ) × ℝ) :
    amplify (b*d) g = amplify d (amplify b g) := by
  rw [mul_comm b d]
  simp only [amplify,Nat.cast_mul,mul_smul,mul_pow,mul_assoc]

theorem IntegralPair.multiple {R : (ι → ℝ) → (Fin r → ℝ) × ℝ} {b c : ℕ}
    (h : IntegralPair s (amplify b ∘ R)) (hd : b ∣ c) :
    IntegralPair s (amplify c ∘ R) := by
  obtain ⟨d,rfl⟩ := hd
  have he : amplify (b*d) ∘ R = amplify d ∘ (amplify b ∘ R) :=
    funext (fun t => amplify_twice d b (R t))
  rw [he]
  refine ⟨fun i => (h.1 i).nat_mul d,?_⟩
  change IntFn (s+s) (fun t => (d:ℝ)^2*((amplify b ∘ R) t).2)
  rw [← Nat.cast_pow]
  exact h.2.nat_mul _

end SarnakK.MixedCentral

namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
  {e : Coordinates K} {r s b c : ℕ} {Z P : Finset (𝓞 K)} {G F : Arcs Z P}
  {A : Stage e r} {T : ℝ}

theorem RawBook.multiple (h : RawBook A G s b T) (hd : b ∣ c) :
    RawBook A G s c T := by
  intro a ha
  obtain ⟨E,R,he,hs,hR⟩ := h a ha
  exact ⟨E,R,he,hs,hR.multiple hd⟩

theorem RawBook.subset (h : RawBook A G s b T) (hf : F ⊆ G) :
    RawBook A F s b T := fun a ha => h a (hf ha)

end SarnakK.PrimeTransfer.ArchPeriod

namespace SarnakK.SimLift
open NumberField

variable {K : Type} [Field K] [NumberField K]
  {e : Coordinates K} {r : ℕ} {S Z : Finset (𝓞 K)}
  {A : Stage e r} {H : ℝ} {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}

theorem Model.subset (h : Model A Z z H) (hs : S ⊆ Z) :
    Model A S z H :=
  ⟨h.nonneg,fun x hx => h.central x (hs hx),fun x hx => h.horizontal x (hs hx)⟩

end SarnakK.SimLift
