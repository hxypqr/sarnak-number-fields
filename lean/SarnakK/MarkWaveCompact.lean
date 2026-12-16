module

public import SarnakK.MarkWaveExtension
public import SarnakK.HeckeBridgeHit

/-!
# Fixed observable coordinates for a product problem

Only the two complex readouts are needed to control the tests on the
ambient space. Their compactification is independent of the size of
the witness list.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Vertical Malcev Axis Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {N k u : ℕ} {P : Finset (𝓞 K)} {w : Track ↥(cube e N)}

theorem complex_control {X : Type} {f : X → ℂ} (h : ∀ x, ‖f x‖ ≤ 1) :
    Controlled f 2 2 := by
  let s : X → Space 2 := fun x => ![(f x).re,(f x).im]
  refine ⟨s,?_,?_⟩
  · intro x
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i
    · exact (Complex.abs_re_le_norm _).trans (h x)
    exact (Complex.abs_im_le_norm _).trans (h x)
  intro x y
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Nat.cast_ofNat,two_mul]
  exact add_le_add (norm_le_pi_norm (s x-s y) 0) (norm_le_pi_norm (s x-s y) 1)

theorem Fibre.compact (G : Fibre K) (hk : k ≤ u) (hu : 4 ≤ u) :
    (G.problem k P w).Controlled u := by
  obtain ⟨s,hs,hf⟩ := Fibre.tests_allowed (P := P)
    (complex_control w.bounded) (complex_control G.bounded) hk hu (by omega)
  exact ⟨4,hu,s,hs,hf⟩

end SarnakK.PrimeTransfer.MarkWave
