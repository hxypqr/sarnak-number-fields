module

public import SarnakK.MarkWaveFormulaOn
public import SarnakK.MarkWaveRecoverLaws

/-!
# Polynomial laws on subgroups in adapted coordinates

Two bounded coordinate changes and the ambient group laws suffice.
Path closure recovers the original degree after the substitution.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open MvPolynomial NumberField Malcev Lifting
open scoped Classical

variable {I J G H K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {s b r : ℕ}

theorem ordinary_le_weighted {w : I → ℕ} (h : ∀ i, 0 < w i) (p : MvPolynomial I ℚ) :
    p.totalDegree ≤ weightedTotalDegree w p := by
  refine Finset.sup_le fun m hm => le_trans ?_ (Finset.le_sup hm)
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul]
  exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (h i)

theorem PolynomialSpace.reduce_laws (X : PolynomialSpace e)
    (h : CoordinateLaws r b X.coord) (hpos : ∀ i, 0 < X.degree i)
    (hbound : ∀ i, X.degree i ≤ s) : CoordinateLaws s b X.coord := by
  refine ⟨h.zero,fun i => ?_⟩
  obtain ⟨⟨p,hp,he⟩,⟨q,hq,hf⟩⟩ := h.formula i
  have ha : ∀ j, 0 < Sum.elim X.degree X.degree j := by rintro (j|j) <;> exact hpos j
  refine ⟨⟨p,⟨?_,hp.num,hp.den⟩,he⟩,⟨q,⟨?_,hq.num,hq.den⟩,hf⟩⟩
  · exact (ordinary_le_weighted hpos p).trans ((X.inverse_degree i he).trans (hbound i))
  exact (ordinary_le_weighted ha q).trans ((X.product_degree i hf).trans (hbound i))

namespace Lifting.CoordinateLaws

variable [Group G] [Group H] [Fintype I] [Fintype J] {X : G → I → ℝ} {Y : H → J → ℝ}

set_option maxHeartbeats 600000 in
theorem pull (h : CoordinateLaws s b X) (hb : 0 < b) (ι : H →* G)
    (hi : Fintype.card I + Fintype.card I ≤ b) (hj : Fintype.card J + Fintype.card J ≤ b)
    (hy : Y 1 = 0) (hf : FormulaOn s b Y (X ∘ ι)) (ht : FormulaOn s b (X ∘ ι) Y) :
    CoordinateLaws (s*s*(s*s)) (tripleCost s b) Y := by
  have hi' : Fintype.card I ≤ b := by omega
  have hj' : Fintype.card J ≤ b := by omega
  have h₁ : FormulaOn s b (X ∘ ι) (fun x => X (ι (x⁻¹))) := by
    intro i
    obtain ⟨p,hp,he⟩ := (h.formula i).1
    exact ⟨p,hp,fun x => by simpa only [Function.comp_apply,map_inv] using he (ι x)⟩
  have h₂ : FormulaOn s b (fun v : H × H => Sum.elim (X (ι v.1)) (X (ι v.2)))
      (fun v => X (ι (v.1*v.2))) := by
    intro i
    obtain ⟨p,hp,he⟩ := (h.formula i).2
    exact ⟨p,hp,fun v => by simpa only [map_mul] using he (ι v.1) (ι v.2)⟩
  have ha := hf.triple h₁ (ht.restrict fun x : H => x⁻¹) hj' hi' hi'
  have hc := (hf.pair hb).triple h₂ (ht.restrict fun v : H × H => v.1*v.2)
    (by rw [Fintype.card_sum]; exact hj) (by rw [Fintype.card_sum]; exact hi) hi'
  refine ⟨hy,fun i => ⟨ha i,?_⟩⟩
  obtain ⟨p,hp,he⟩ := hc i
  exact ⟨p,hp,fun x y => he (x,y)⟩

end Lifting.CoordinateLaws
end SarnakK.PrimeTransfer.MarkWave
