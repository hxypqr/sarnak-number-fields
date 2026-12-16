module

public import SarnakK.RowSignPrices

/-!
# One exponent controls every finite-stage enlargement
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {ι : Type} {r k d : ℕ} {D C T : ι → ℝ}
local notation "dK" => Module.finrank ℚ K

namespace PowerBound

set_option maxHeartbeats 2500000 in
theorem prices {A : ι → Stage e r} (L : ∀ i, Ladder (A i).law.scale (T i) k)
    (hA : ∀ i, (A i).d = d) (hb : PowerBound D (fun i => (A i).law.scale))
    (hc : PowerBound D C) (ht : PowerBound D T) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ i, Prices (A i) (C i) (L i) (D i^m) := by
  obtain ⟨s,hs⟩ := ladder_degrees k 51
  have hn := hb.step ht L 51
  have h₀ := hb.step ht L 0
  have hG : PowerBound D (fun i => (L i).guard) := by
    simp only [Ladder.guard,hs]
    exact hb.transit hn s
  have hs' : ∀ i, (L i).degree = s+s+(s+s) := fun i => by rw [Ladder.degree,hs]
  have h₂ := two hb.base
  have ht' : PowerBound D (fun i => (L i).guard*2^(L i).degree) := by
    simp only [hs']
    exact hG.mul (h₂.pow _)
  have hp : PowerBound D (fun i => (A i).price (L i).guard (L i).degree) :=
    (h₂.mul ht').add (hb.mul (ht'.pow 2))
  have hw : PowerBound D (fun i => C i ^ 4 *
      gridWidth (A i).d (2*(A i).price (L i).guard (L i).degree)) := by
    simp only [hA]
    exact (hc.pow 4).mul ((h₂.mul hp).width d)
  have hf := (h₂.mul hb).mul (h₂.mul ht').ceil
  have hS : PowerBound D (fun i => (shiftCost r (L i).guard (L i).degree:ℝ)) := by
    simp only [hs']
    exact hG.shift _ _
  have hm : PowerBound D (fun i =>
      (markCount r (A i).law.scale ((L i).cost 51) ((L i).deg 51):ℝ)) := by
    unfold markCount
    push_cast
    exact h₂.mul hS
  have hJ : PowerBound D (fun i => (shiftCost r ((L i).cost 0) ((L i).deg 0):ℝ)) := by
    simp only [Ladder.start]
    exact h₀.shift _ _
  have hO := hc.space hn dK
  have hF : PowerBound D (fun i => (frameCount dK r (L i) (C i):ℝ)) := by
    unfold frameCount
    push_cast
    simp only [hs]
    exact ((((hn.shift r s).mul (const hb.base (Nat.cast_nonneg dK))).mul hO).add
      (one hb.base))
  obtain ⟨n₁,h₁,b₁⟩ := ht.dominates
  obtain ⟨n₂,_,b₂⟩ := hn.dominates
  obtain ⟨n₃,_,b₃⟩ := hm.dominates
  obtain ⟨n₄,_,b₄⟩ := hS.dominates
  obtain ⟨n₅,_,b₅⟩ := hJ.dominates
  obtain ⟨n₆,_,b₆⟩ := hO.dominates
  obtain ⟨n₇,_,b₇⟩ := hF.dominates
  obtain ⟨n₈,_,b₈⟩ := hf.dominates
  obtain ⟨n₉,_,b₉⟩ := hp.dominates
  obtain ⟨n₁₀,_,b₁₀⟩ := hw.dominates
  refine ⟨n₁+n₂+n₃+n₄+n₅+n₆+n₇+n₈+n₉+n₁₀,by omega,fun i =>
    ⟨b₁ _ (by omega) i,b₂ _ (by omega) i,b₃ _ (by omega) i,b₄ _ (by omega) i,
     b₅ _ (by omega) i,b₆ _ (by omega) i,b₇ _ (by omega) i,b₈ _ (by omega) i,
     b₉ _ (by omega) i,b₁₀ _ (by omega) i⟩⟩

end PowerBound

end SarnakK.SimLift
