module

public import SarnakK.DetectKLineMean

/-! # Choosing one common label for the line estimates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

open Lifting Lifting.Interpolation
variable {L j d B q : ℕ} {f : 𝓞 K → ℝ}

open AddCircle Vertical
open scoped ComplexConjugate

variable {M H W : ℕ} {ε : ℝ}

variable {D : ℕ} {g : 𝓞 K → ℝ}


variable {N R : ℕ} {x v : 𝓞 K}


variable {I : Type} {F : 𝓞 K → ℂ}

theorem GoodLines.select (h : GoodLines e L R N M F) (hl : 0 < L) (hr : 0 < R)
    (S : Finset I) (φ : I → 𝓞 K → ℝ) (hm : M*S.card ≤ B) (hw : W ≤ B)
    (hit : ∀ x v, (M:ℝ)⁻¹ ≤ ‖lineMean N F x v‖ →
      ∃ i ∈ S, ∀ j, 0 < j → j ≤ d → Near (jet d j (φ i) x v) (W/(N:ℝ)^j)) :
    ∃ i ∈ S, Lines e d L R N B (φ i) := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hl⟩⟩
  let _ : Nonempty (Fin R) := ⟨⟨0,hr⟩⟩
  let g := fun i (z : Fin dK → Fin L) (w : Fin dK → Fin R) =>
    ∀ j, 0 < j → j ≤ d → Near (jet d j (φ i) (e.symm (gridPoint z)) (e.symm (gridPoint w)))
      (W/(N:ℝ)^j)
  have h₁ : Dense M (fun z => ∃ i ∈ S, Dense (M*S.card) (g i z)) := by
    refine Dense.mono h (fun z hz => ?_) le_rfl
    exact Dense.pick S (fun i => g i z) (Dense.mono hz (fun w h' => hit _ _ h') le_rfl)
  obtain ⟨i,hi,hi'⟩ := Dense.pick S (fun i z => Dense (M*S.card) (g i z)) h₁
  exact ⟨i,hi,Dense.mono hi' (fun z hz => Dense.mono hz (fun w h' j hj hj' =>
    (h' j hj hj').mono (by gcongr)) hm) hm⟩

end SarnakK.PrimeTransfer.MarkWave.Weyl
