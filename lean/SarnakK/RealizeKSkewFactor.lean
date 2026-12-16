module

public import SarnakK.RealizeKSkew

/-!
# Factoring the crossed derivative test

On the support of the weights a common character accounts for the
affine offset. The remaining two-variable kernel is the alternating
part of the local frequency map.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {I G : Type} [AddCommGroup G] {φ ψ : G → AddChar G ℂ} {U : Set G}
  {α g : G → ℂ} {s : I → G}

def weighted (α : G → ℂ) (ψ : G → AddChar G ℂ) (g : G → ℂ) (h x : G) :=
  α h * ψ h x * g x

theorem common_offset (h : LocallyAdditive φ U)
    (he : ∀ x, α x ≠ 0 → ∀ y, α y ≠ 0 → φ (x-y) = ψ x - ψ y)
    (hs : ∀ i, s i ∈ U) (hd : ∀ i j, s i - s j ∈ U) (a : G) :
    ∃ θ : AddChar G ℂ, ∀ i, α (a+s i) ≠ 0 → ψ (a+s i) = θ + φ (s i) := by
  by_cases hv : ∃ j, α (a+s j) ≠ 0
  · obtain ⟨j,hj⟩ := hv
    refine ⟨ψ (a+s j) - φ (s j),fun i hi => ?_⟩
    have hp := he _ hi _ hj
    rw [add_sub_add_left_eq_sub,h.sub (hs _) (hs _) (hd _ _)] at hp
    rw [sub_eq_sub_iff_add_eq_add] at hp
    exact add_right_cancel (show ψ (a+s i) + φ (s j) =
      ψ (a+s j) - φ (s j) + φ (s i) + φ (s j) by rw [← hp]; abel)
  exact ⟨0,fun i hi => (hv ⟨i,hi⟩).elim⟩

theorem factor_cross [Fintype G] (h : LocallyAdditive φ U)
    (he : ∀ x, α x ≠ 0 → ∀ y, α y ≠ 0 → φ (x-y) = ψ x - ψ y)
    (hs : ∀ i, s i ∈ U) (hd : ∀ i j, s i - s j ∈ U)
    (ha : ∀ x, ‖α x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (a x : G) :
    ∃ u : I → ℂ, (∀ i, ‖u i‖ ≤ 1) ∧ ∀ i j,
      weighted α ψ g (a+s i) (x+s j) * conj (weighted α ψ g (a+s j) (x+s i)) =
        u i * conj (u j) * skew φ (s i) (s j) := by
  obtain ⟨θ,hθ⟩ := common_offset h he hs hd a
  let u (i : I) := α (a+s i) * ψ (a+s i) x * conj (θ (s i) * g (x+s i))
  refine ⟨u,fun i => ?_,fun i j => ?_⟩
  · simp only [u,norm_mul,AddChar.norm_apply,Complex.norm_conj,mul_one,one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (hg _)
  by_cases hi : α (a+s i) = 0
  · simp [weighted,u,hi]
  by_cases hj : α (a+s j) = 0
  · simp [weighted,u,hj]
  simp only [weighted,u,hθ i hi,hθ j hj,AddChar.add_apply,AddChar.map_add_eq_mul,
    skew,map_mul,starRingEnd_self_apply]
  ring

end SarnakK.Hecke.CoordinateInverse.Derivative
