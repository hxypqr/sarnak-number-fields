module

public import SarnakK.LawEntropyLayout
public import SarnakK.LawEntropyLift
public import SarnakK.LawEntropySlice

/-!
# Reading history words with the modulus used for alignment

The lower period may be replaced by any public period that gives
the same weight. The combined weight with the chosen suffix then
gives exactly the terminal error on the smaller cube.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {R : ℕ → ℝ}
    {U : Ultrafilter ℕ} {A : EntropyState e R U} {H G : EntropyHistory e R U}

def EntropyLayout.baseIndex (C : EntropyLayout (EntropyHistory.start A) H) :
    C.slots.Tuple ≃ H.Index where
  toFun j := C.suffix.join ((),C.index j)
  invFun i := C.index.symm (C.suffix.join.symm i).2
  left_inv j := by simp
  right_inv i := by
    obtain ⟨⟨⟨⟩,j⟩,rfl⟩ := C.suffix.join.surjective i
    simp

theorem EntropyLayout.base_prob (C : EntropyLayout (EntropyHistory.start A) H)
    (j : C.slots.Tuple) : H.prob (C.baseIndex j) = C.slots.prob j := by
  change H.prob (C.suffix.join ((),C.index j)) = _
  rw [C.suffix.product,C.prob]
  exact one_mul _

theorem EntropyLayout.base_value (C : EntropyLayout (EntropyHistory.start A) H)
    (j : C.slots.Tuple) (x : 𝓞 K) :
    (H.state (C.baseIndex j)).value x = A.value x * C.slots.mark j x :=
  C.weight () j x

theorem EntropyLayout.base_sum (C : EntropyLayout (EntropyHistory.start A) H)
    (f : H.Index → ℝ) :
    ∑ j, C.slots.prob j * f (C.baseIndex j) = ∑ i, H.prob i * f i :=
  Fintype.sum_equiv C.baseIndex _ _ fun j => by rw [C.base_prob]

variable (D : EntropyLayout H G) (i : H.Index) (b : D.slots.Tuple) {q : Ideal (𝓞 K)}
    (W : (𝓞 K ⧸ q) → ℝ) (hw : ∀ x, W (Ideal.Quotient.mk q x) = (H.state i).value x)
    (hc : ∀ l, IsCoprime q (chosenIdeals D.slots.ideals b l))
    (hp : Pairwise (fun j k => IsCoprime (D.slots.ideals j) (D.slots.ideals k)))

include hw in
theorem EntropyLayout.combined_value (x : 𝓞 K) :
    combinedWeight q (chosenIdeals D.slots.ideals b) hc (chosenIdeals_coprime _ hp b) W
      (Ideal.Quotient.mk _ x) = (G.state (D.suffix.join (i,D.index b))).value x := by
  rw [D.weight,combinedWeight,IdealLaw.crt_mk]
  exact congrArg (· * D.slots.mark b x) (hw x)

include hw in
theorem EntropyLayout.anchor_error {ζ : ℝ}
    (up : EntropySlice (G.state (D.suffix.join (i,D.index b))) ζ)
    (w : EntropyWord up.state) (hr : (q ⊓ ⨅ l, chosenIdeals D.slots.ideals b l) ≠ ⊥) :
    wordError e up.state.law _ hr
      (combinedWeight q (chosenIdeals D.slots.ideals b) hc (chosenIdeals_coprime _ hp b) W)
      up.state.site w.pick = w.error :=
  up.state.sampled.wordError_lift hr up.state.ne _ _
    (D.combined_value i b W hw hc hp) up.state.site w.pick

end SarnakK.OrdinaryLaw
