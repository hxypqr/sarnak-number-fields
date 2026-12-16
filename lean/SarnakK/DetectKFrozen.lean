module

public import SarnakK.DetectKTransport

/-! # The frozen test on a smaller logarithmic subgroup -/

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


open AddCircle
local notation "𝕋" => AddCircle (1:ℝ)

structure Test (A : X.CentralData s M) (B : ℕ) (ψ : X.G → ℂ) (m : ℤ) : Prop where
  nonzero : m ≠ 0
  height : |m| ≤ (B:ℤ)
  unit : ∀ x, ‖ψ x‖ ≤ 1
  character : ∀ (t : ℝ) x, ψ (A.Z.z t*x) = fourier m (t:𝕋) * ψ x
  lattice : ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ ∀ x z,
    (∀ i, IntegerMultiple q (X.coord z i)) → ψ (x*z) = ψ x
  lip : ∀ x y, ‖ψ x-ψ y‖ ≤ B * ‖X.coord (x*y⁻¹)‖

variable {ψ : X.G → ℂ} {m : ℤ}

theorem Test.mono (h : Test A B ψ m) (hb : B ≤ P) : Test A P ψ m := by
  obtain ⟨q,hq,hq',hh⟩ := h.lattice
  exact ⟨h.nonzero,h.height.trans (by exact_mod_cast hb),h.unit,h.character,
    ⟨q,hq,hq'.trans hb,hh⟩,fun x y => (h.lip x y).trans (by gcongr)⟩

def testCost (s : ℕ) := 1+transportCost s+latticeCost s

def timeCost (s : ℕ) := 1+relativeCost s+1

namespace Stage
variable (T : Stage A L B g)

def frozen (ψ : X.G → ℂ) (a : 𝓞 K) (x : X.G) := ψ (T.ε a*x*T.γ a)

theorem frozen_lip (h : Control A B) (hs : CentralSignal A L g ψ m)
    {a : 𝓞 K} (ha : PositiveBox e L a) (x y : X.G) :
    ‖T.frozen ψ a x-T.frozen ψ a y‖ ≤ (B^testCost s:ℕ) * ‖X.coord (x*y⁻¹)‖ := by
  have hb : B ≤ B^testCost s := Nat.le_self_pow (by unfold testCost; omega) _
  by_cases he : ‖X.coord (x*y⁻¹)‖ ≤ 1
  · refine (hs.lip _ _).trans ?_
    rw [show T.ε a*x*T.γ a*(T.ε a*y*T.γ a)⁻¹ = T.ε a*(x*y⁻¹)*(T.ε a)⁻¹ by group]
    refine (mul_le_mul_of_nonneg_left (h.conjugate (T.smooth.norm a ha) he)
      (Nat.cast_nonneg M)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h₁ : M * B^transportCost s ≤ B^testCost s := by
      refine (Nat.mul_le_mul_right _ h.height).trans ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_right h.pos (by unfold testCost; omega)
    exact_mod_cast h₁
  have h₁ : (2:ℝ) ≤ (B^testCost s:ℕ) := by exact_mod_cast h.two.trans hb
  refine (norm_sub_le _ _).trans ((add_le_add (hs.unit _) (hs.unit _)).trans ?_)
  rw [one_add_one_eq_two]
  exact h₁.trans (le_mul_of_one_le_right (by positivity) (le_of_not_ge he))

theorem frozen_test (h : Control A B) (hg : X.ExactGrid)
    (hs : CentralSignal A L g ψ m) {a : 𝓞 K} (ha : PositiveBox e L a) :
    Test A (B^testCost s) (T.frozen ψ a) m := by
  have hb : M ≤ B^testCost s := h.height.trans (Nat.le_self_pow (by unfold testCost; omega) _)
  refine ⟨hs.nonzero,hs.height.trans (by exact_mod_cast hb),fun _ => hs.unit _,?_,?_,
    T.frozen_lip h hs ha⟩
  · intro t x
    unfold frozen
    rw [← mul_assoc,← A.Z.central,mul_assoc,mul_assoc,hs.character,← mul_assoc]
  obtain ⟨q,hq,hq',hh⟩ := T.periodic.conjugation h hg
  refine ⟨q,hq,hq'.trans (Nat.pow_le_pow_right h.pos (Nat.le_add_left _ _)),?_⟩
  intro x z hz
  unfold frozen
  rw [show T.ε a*(x*z)*T.γ a = T.ε a*x*T.γ a*((T.γ a)⁻¹*z*T.γ a) by group]
  exact hs.lattice _ _ (hh a z hz)

end Stage
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
