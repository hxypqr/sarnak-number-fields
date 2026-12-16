module

public import SarnakK.MarkWaveTagged

/-!
# Reduction to the proper subgroup branch of descent

The quotient, metric, projected path lifting, dimension bounds and
kernel-zero branch are provided by the flag. The subgroup catalogue
only has to treat a normalized character signal.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Tag
open NumberField Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {s : ℕ}
    {A : BallSupply K} {R : Tag e s}

def Proper (R : Tag e s) (A : BallSupply K) : Prop :=
  ∀ u D : ℕ → ℕ, TowerBound u → TowerBound D → (∀ n, 0 < u n) →
    ∃ v w t : ℕ → ℕ, TowerBound v ∧ TowerBound w ∧ TowerBound t ∧
      (∀ n, 4*u n ≤ v n) ∧ ∀ n i : ℕ, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ p, Fintype (PrimeAlphabet P p)] {ξ c : ℝ} {h L : ℕ},
      A.Cell i ξ c P → SideRange i h → h ≤ D n * L → t n ≤ L → 0 < L →
      ∀ {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G],
      ∀ {S : Bundle K G B} {d k : ℕ} (U : Flag e S (d+1) k s),
        R U n → Data R.family S n k → (k+1)^2 ≤ u n →
        Nonempty (Catalogue S e R.family n k i h (8*u n) (v n) (w n) L
          (MarkWave.conjugateCost k s k) U.line P)

theorem Proper.catalogues (hp : R.Proper A) (hR : R.Closed) : Catalogues e R.family A := by
  intro u D hu hD hpos
  obtain ⟨v,w,t,hv,hw,ht,hv',ha⟩ := hp u D hu hD hpos
  refine ⟨v,w,t,hv,hw,ht,?_⟩
  intro n i hi P _ ξ c h L hc hh hL htL hL' G B _ _ _ _ S k hS hk hr
  obtain ⟨d,F,hF,hrep⟩ := hS.shape
  cases d with
  | zero => exact (hr.ne' F.rank).elim
  | succ d =>
    obtain ⟨a⟩ := ha n i hi hc hh hL htL hL' F hF hS hk
    have h₁ := Nat.pow_le_pow_left (show 2*k+1 ≤ 2*(k+1) by omega) 2
    rw [mul_pow] at h₁
    exact central F hR hF hrep hS hk (h₁.trans ((Nat.mul_le_mul_left 4 hk).trans (hv' n))) a

theorem Proper.descent (hp : R.Proper A) (hR : R.Closed) :
    (Kernel e R.family).Descent A :=
  (hp.catalogues hR).descent

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Tag
