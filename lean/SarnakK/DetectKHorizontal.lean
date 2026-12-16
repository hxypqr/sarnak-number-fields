module

public import SarnakK.DetectKFreezeSelection

/-!
# A single-character inverse estimate on a fixed logarithmic subgroup

A failure of vertical cancellation yields one integral horizontal
character whose ordinary scalar exponential has a large mean on
a polynomial-size subcube. No group factorization is included.
-/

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


def Estimate (e : Coordinates K) (s : ℕ) : Prop :=
  ∃ D : ℕ → ℕ, (∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => D (u n))) ∧
    (∀ r, 0 < D r) ∧ ∀ r B L : ℕ, 11 ≤ B → B^D r ≤ L →
    ∀ {X : PolynomialSpace e} {M : ℕ} (A : X.CentralData s M), X.ExactGrid →
      Control A B → Fintype.card X.I ≤ r →
    ∀ U : Slice A, plane B U.V → (∀ t, A.Z.z t ∈ U.H) →
    ∀ f : 𝓞 K → X.G, f ∈ X.paths → (∀ t, f t ∈ U.H) →
    ∀ ψ m, Test A B ψ m → (B:ℝ)⁻¹ ≤ ‖cubeMean e L ψ f‖ →
    ∃ k : X.I → ℤ, Short.size (B^D r) k ∧ U.Character k ∧
      Weyl.Progression e L (B^D r) (χ A k ∘ f)

variable {N q D : ℕ} {a : 𝓞 K} {f : 𝓞 K → ℝ}

theorem compose_progression (h : Weyl.Progression e N P (f ∘ Weyl.site a q))
    (hp : 0 < P) (ha : PositiveBox e (L-q*N) a) (hq : 0 < q) (hq' : q ≤ D)
    (hb : q*N ≤ L) (hl : L ≤ D*N) : Weyl.Progression e L (D*P) f := by
  obtain ⟨b,hb',u,T,hu,hu',ht,hT,hm⟩ := h
  have he : (f ∘ Weyl.site a q) ∘ Weyl.site b u =
      f ∘ Weyl.site (Weyl.site a q b) (q*u) := by
    funext x
    simp only [Function.comp_apply,Weyl.site,smul_add,mul_smul,add_assoc]
  rw [he] at hm
  refine ⟨Weyl.site a q b,?_,q*u,T,by positivity,Nat.mul_le_mul hq' hu',ht,?_,?_⟩
  · rw [Weyl.site,map_add,map_nsmul]
    refine (norm_add_le _ _).trans ((add_le_add ha.raw (norm_nsmul_le.trans
      (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _)))).trans ?_)
    rw [Nat.cast_sub hb,Nat.cast_mul,sub_add_cancel]
  · rw [mul_assoc]
    exact hl.trans (Nat.mul_le_mul_left D hT)
  exact (inv_anti₀ (by positivity) (Nat.cast_le.mpr
    (Nat.le_mul_of_pos_left _ (hq.trans_le hq')))).trans hm

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
