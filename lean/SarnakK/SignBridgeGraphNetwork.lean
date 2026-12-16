module

public import SarnakK.SignBridgeGraphSeparate
public import SarnakK.RowSignNetwork

/-!
# A pruned symmetric network for the simultaneous lifting theorem
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open SimLift

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {i u k H N J D : ℕ}
    {A : BallSupply K} {B L X θ C M δ β c : ℝ} {P : Finset (𝓞 K)}
variable {Z R : Finset (𝓞 K)} {Q : ℕ} {F : ↥Z → 𝓞 K → ℂ}
    {E E' : Finset ((↥Z × ↥R) × (↥Z × ↥R))}

set_option maxHeartbeats 400000 in
theorem Rich.network (h : Rich Z R E F H Q N L X B C θ)
    (hp : ∀ p ∈ R, Prime (Ideal.span {p}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑R)
    (ht : 0 < θ) (hC : 0 < C)
    (hd : ∀ a ∈ E, rationalBelow a.1.2.val ≠ rationalBelow a.2.2.val) :
    ∃ W : Finset (𝓞 K), Network (I := Z) (P := R) E W (θ/C) ∧
      (E.card:ℝ) - θ/C * (R.card:ℝ)^2 * Z.card ≤
        (induced E (fun a => a.1.val) W).card - θ/C * (R.card:ℝ)^2 * W.card := by
  have hb : 2 * (θ/C * (R.card:ℝ)^2 / 2) * Z.card < E.card := by
    apply lt_of_mul_lt_mul_left _ hC.le
    refine lt_of_eq_of_lt ?_ (h.volume ht.le hC)
    field_simp
  obtain ⟨W,hw,hw',hcost,hdeg⟩ := prune_edges E (fun a => a.1.val) Z
    (fun a b he => h.symmetric (a,b) he) (fun a => a.1.property) (by positivity) hb
  rw [show 2 * (θ/C * (R.card:ℝ)^2 / 2) = θ/C * (R.card:ℝ)^2 by ring] at hcost
  refine ⟨W,?_,hcost⟩
  refine ⟨hp,hi,?_,?_,?_,hw,hw',div_pos ht hC,hdeg⟩
  · intro a b c h₁ h₂ h₃
    exact h.unique a b c (h.activeEdges h₁) (h.activeEdges h₂) h₃
  · intro a b he
    exact h.symmetric (a,b) he
  · intro a b he
    exact hd (a,b) he

end SarnakK.PrimeTransfer.MarkGraph
