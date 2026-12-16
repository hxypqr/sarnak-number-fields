module

public import SarnakK.HeckeBridgeCharacterTest
public import SarnakK.HeckeBridgeTransport

/-!
# Normalize the initial group element one step before the positive cube
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

open Vertical AddCircle
local notation "𝕋" => AddCircle (1:ℝ)
variable {Γ : Subgroup G} {Λ : Subgroup H}

variable [PseudoMetricSpace G]
    {e : Coordinates K} {q L u M : ℕ} {k : ℤ} {Z : CentralLine Γ} {ψ : G → ℂ}

theorem CharacterTest.translate (hf : CharacterTest Z k u ψ) (a : G)
    (ha : ∀ x y, dist (a*x) (a*y) ≤ M * dist x y) :
    CharacterTest Z k (u*M) (fun x => ψ (a*x)) where
  unit _ := hf.unit _
  lattice x g hg := by rw [← mul_assoc,hf.lattice _ _ hg]
  character t x := by rw [← mul_assoc,← Z.central,mul_assoc,hf.character]
  lip x y := by
    rw [Nat.cast_mul,mul_assoc]
    exact (hf.lip _ _).trans (mul_le_mul_of_nonneg_left (ha _ _) (Nat.cast_nonneg _))

def firstPoint (e : Coordinates K) := e.symm (fun _ => (1:ℤ))

def pivot (e : Coordinates K) (t : 𝓞 K) (q : ℕ) := t - (q:𝓞 K)*firstPoint e

def renormalize (l : 𝓞 K → G) (a z : G) (b : 𝓞 K) (q : ℕ) (x : 𝓞 K) :=
  a⁻¹ * l (b+(q:𝓞 K)*x) * z⁻¹

def cubeMean (e : Coordinates K) (L : ℕ) (ψ : G → ℂ) (g : 𝓞 K → G) :=
  𝔼 t : ↥(cube e L), ψ (g (firstPoint e + t.val))

theorem firstPoint_coords (e : Coordinates K) (t : 𝓞 K) (i : Fin (Module.finrank ℚ K)) :
    e (firstPoint e + t) i = 1 + e t i := by
  rw [firstPoint,map_add,AddEquiv.apply_symm_apply,Pi.add_apply]

theorem CharacterTest.normalized_mean (hf : CharacterTest Z k u ψ) (l : 𝓞 K → G)
    (a : G) {z : G} (hz : z ∈ Γ) (t : 𝓞 K) (L q : ℕ) :
    cubeMean e L (fun x => ψ (a*x)) (renormalize l a z (pivot e t q) q) =
      𝔼 x : ↥(cube e L), ψ (l (t + q • x.val)) := by
  unfold cubeMean
  apply Finset.expect_congr rfl
  intro x _
  dsimp only [renormalize]
  rw [← mul_assoc,mul_inv_cancel_left,hf.lattice _ _ (Γ.inv_mem hz),
    pivot,mul_add,← add_assoc,sub_add_cancel,nsmul_eq_mul]

omit [NumberField K] [PseudoMetricSpace G] in
theorem renormalize_zero {l : 𝓞 K → G} {a z : G} {b : 𝓞 K}
    (he : l b = a*z) : renormalize l a z b q 0 = 1 := by
  rw [renormalize,mul_zero,add_zero,he,inv_mul_cancel_left,mul_inv_cancel]

omit [PseudoMetricSpace G] in
theorem renormalize_mem {U : Subgroup (𝓞 K → G)} (h : Bundle.HasGrades e U)
    (hc : ∀ g, (fun _ => g) ∈ U) {l : 𝓞 K → G} (hl : l ∈ U)
    (a z : G) (b : 𝓞 K) (q : ℕ) : renormalize l a z b q ∈ U := by
  obtain ⟨m,w,x,hx⟩ := h
  exact U.mul_mem (U.mul_mem (hc (a⁻¹)) (hx.affine hl b (q:𝓞 K))) (hc (z⁻¹))

def Representatives (Γ : Subgroup G) (M : ℕ) : Prop :=
  ∀ x : G, ∃ a : G, ∃ z ∈ Γ, x = a*z ∧ dist 1 a ≤ M ∧
    ∀ y w, dist (a*y) (a*w) ≤ M * dist y w

open LiftScale

theorem normalized_test {l : 𝓞 K → G} {U : Subgroup (𝓞 K → G)}
    (hrep : Representatives Γ M) (h : Bundle.HasGrades e U)
    (hc : ∀ g, (fun _ => g) ∈ U) (hl : l ∈ U) (hf : CharacterTest Z k u ψ)
    (t : 𝓞 K) (hlarge : (gain u:ℝ)⁻¹ < ‖𝔼 x : ↥(cube e L), ψ (l (t + q • x.val))‖) :
    ∃ a : G, ∃ z ∈ Γ, dist 1 a ≤ M ∧
      CharacterTest Z k (u*M) (fun x => ψ (a*x)) ∧
      renormalize l a z (pivot e t q) q ∈ U ∧ renormalize l a z (pivot e t q) q 0 = 1 ∧
      (gain u:ℝ)⁻¹ < ‖cubeMean e L (fun x => ψ (a*x))
        (renormalize l a z (pivot e t q) q)‖ := by
  obtain ⟨a,z,hz,he,ha,hb⟩ := hrep (l (pivot e t q))
  exact ⟨a,z,hz,ha,hf.translate a hb,renormalize_mem h hc hl _ _ _ _,renormalize_zero he,
    by rwa [hf.normalized_mean l a hz t L q]⟩

end Lifting
end SarnakK.PrimeTransfer.MarkWave
