module

public import SarnakK.MarkWaveFactor
public import SarnakK.HeckeBridgeRegular
public import SarnakK.HeckeBridgeTransport

/-!
# A kernel class for right-lattice bundles

The structural predicate carries geometric information used by each
descent. Compact sections, global lifts and injectivity in rank zero
give the remaining conditions for the general kernel induction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle
open NumberField
open scoped Classical BigOperators

abbrev Predicate (K : Type) [Field K] :=
  ∀ {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G],
    Bundle K G B → ℕ → ℕ → Prop

variable {K : Type} [Field K] {G B : Type} [Group G] [Group B]
    [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]

structure Data (R : Predicate K) (S : Bundle K G B) (n k : ℕ) : Prop where
  shape : R S n k
  bounded : ∃ m ≤ k, Nonempty (SectionBound S.Γ m k)
  base : S.Projected S.base
  zero : S.rank = 0 → Function.Injective S.φ

variable [NumberField K]

def Kernel (e : Coordinates K) (R : Predicate K) : LiftProblem.KernelClass e where
  holds {P N} p n u :=
    ∃ G B : Type, ∃ (_ : Group G) (_ : Group B) (_ : PseudoMetricSpace G)
        (_ : IsIsometricSMul Gᵐᵒᵖ G),
    ∃ (S : Bundle K G B) (tests : Set (↥(cube e N) → G ⧸ S.Γ → ℝ)) (k : ℕ),
      p = S.problem e N P tests ∧ (∀ d : ↥P, d.val ≠ 0) ∧ Data R S n k ∧
      (∀ F ∈ tests, Regular e N k S.Γ F) ∧ (k+1)^2 ≤ u
  mono := by
    rintro P N p n u v ⟨G,B,a,b,c,d,S,t,k,he,hp,h,hf,hk⟩ huv
    exact ⟨G,B,a,b,c,d,S,t,k,he,hp,h,hf,hk.trans huv⟩
  controlled := by
    rintro P N p n u ⟨G,B,a,b,c,d,S,t,k,rfl,_,h,hf,hk⟩
    obtain ⟨m,hm,⟨s⟩⟩ := h.bounded
    have h₁ : k*(k+1) ≤ u :=
      (Nat.mul_le_mul_right (k+1) (Nat.le_succ k)).trans (by rwa [sq] at hk)
    exact ⟨m,hm.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans h₁),
      s.label,s.norm,fun F hF => (hf F hF).allowed s h₁⟩
  terminal := by
    rintro P N p n u ⟨G,B,a,b,c,d,S,t,k,rfl,hp,h,_,_⟩ hr
    obtain ⟨f,hf,hg⟩ := h.base
    exact unique t (h.zero hr) hp hf hg

theorem Data.holds {R : Predicate K} {S : Bundle K G B} {n k u : ℕ}
    (h : Data R S n k) {e : Coordinates K} {N : ℕ} {P : Finset (𝓞 K)}
    (hp : ∀ d : ↥P, d.val ≠ 0)
    {tests : Set (↥(cube e N) → G ⧸ S.Γ → ℝ)}
    (hf : ∀ F ∈ tests, Regular e N k S.Γ F) (hk : (k+1)^2 ≤ u) :
    (Kernel e R).holds (S.problem e N P tests) n u :=
  ⟨G,B,inferInstance,inferInstance,inferInstance,inferInstance,S,tests,k,rfl,hp,h,hf,hk⟩

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle
