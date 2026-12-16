module

public import SarnakK.CharBridgeFamily
public import SarnakK.ProfileRadial

/-! # Uniform seminorm control along repeated Euler derivatives -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open scoped Pointwise

namespace ProfileFamily
variable {W : ℕ → C(mixedEmbedding.mixedSpace K,ℂ)} {S : Set (mixedEmbedding.mixedSpace K)}
    (h : ProfileFamily W S)
include h

theorem radial {r : ℝ} (hr : 0 < r) (hl : ∀ z ∈ S, r ≤ mixedEmbedding.norm z) (k : ℕ) :
    ∃ T : ℕ → C(V,ℂ), ∃ hT : ProfileFamily T S, ∀ u : ℕ, ∀ τ : ↥(normOne K) →ₜ* Circle,
      CompactFourier.radialMap^[k] (radialProfile τ (W u) (h.compact_test u)) =
        radialProfile τ (T u) (hT.compact_test u) := by
  induction k with
  | zero => exact ⟨W,h,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨F,hF,h₁⟩ := ih
    let a := (dK:ℝ)⁻¹
    let g (u : ℕ) (z : V) := a • (fderiv ℝ (F u) z) z
    have hg : PolySmooth g :=
      (PolySmooth.fixed (contDiff_const (c:=a))).smul
        (hF.smooth.fderiv_fam.eval (PolySmooth.fixed contDiff_id))
    let T (u : ℕ) : C(V,ℂ) := ⟨g u,(hg.smooth u).continuous⟩
    have hT : ProfileFamily T S := by
      refine ⟨hg,hF.compact,hF.nz,?_⟩
      intro u z hz
      by_contra hn
      have hsub : tsupport (F u) ⊆ S :=
        closure_minimal (fun y hy => hF.support u y hy) hF.compact.isClosed
      apply hz
      change a • (fderiv ℝ (F u) z) z = 0
      rw [fderiv_of_notMem_tsupport ℝ (fun ht => hn (hsub ht))]
      exact smul_zero _
    refine ⟨T,hT,?_⟩
    intro u τ
    rw [Function.iterate_succ_apply',h₁ u τ]
    exact profile_radial_eq τ (F u) (T u) (hF.compact_test u) (hT.compact_test u)
      (hF.smooth.smooth u) (fun _ => rfl) hr
      (fun z hz => hl z (hF.support u z hz)) (fun z hz => hl z (hT.support u z hz))

end ProfileFamily
end SarnakK.Hecke