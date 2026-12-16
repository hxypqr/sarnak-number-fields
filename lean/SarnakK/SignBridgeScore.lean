module

public import SarnakK.SignBridgeLonger

/-!
# Uniform scalar estimate for the second band

The realization may lose half the error on the complement of the
annulus. After the cost, the class and the width have been fixed,
any diverging sequence of short sides works. The large sampling
radius can still depend on the prime scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField
open scoped Classical NumberField BigOperators
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def LongScore (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (T : Finset (𝓞 K))
    (P h : ℕ) (X L c ε v : ℝ) : Prop :=
  ∃ A : 𝓞 K → ℝ,
    (∀ n ∉ annulus K (2*L) X, A n = 0) ∧
    PullbackCost e S T (annulus K (2*(4*L)) (X/P)) h c A ∧
    |v - (∑ n ∈ annulus K (2*L) X, markAt T n * (weight .liouville n * A n)) / X^dK| ≤ ε/2

theorem longScore_bound (e : Coordinates K) (S : Set (𝓞 K → ℂ)) {L c ε : ℝ}
    (hL : 1 < L) (hc : 0 < c) (hε : 0 < ε)
    (hm : RegularLocal (maximalAverage e S (2*(4*L))))
    (T : ℕ → Finset (𝓞 K)) (hne : ∀ᶠ P in atTop, Nonempty ↥(T P))
    (ht : ∀ P, ∀ p ∈ T P, Prime (Ideal.span {p}) ∧
      (Ideal.absNorm (Ideal.span {p}) : ℝ) ≤ 5/4 * (P : ℝ)^dK)
    (hs : ∀ P : ℕ, 0 < P → ∀ X : ℝ, ∀ p ∈ T P, ∀ x,
      p*x ∈ annulus K (2*L) X → x ∈ annulus K (4*L) (X / P))
    {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) :
    ∀ᶠ P : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ v,
      LongScore e S (T P) P (H P) (P * X) L c ε v → |v| ≤ ε := by
  have hu := sign_longer_regular e S hL hc hm (ε/2) (half_pos hε)
  filter_upwards [hH.eventually hu,hne,eventually_gt_atTop 0] with P hu' hn hp
  have hP : 0 < (P : ℝ) := Nat.cast_pos.mpr hp
  have hx : Tendsto (fun X : ℝ => P * X) atTop atTop := tendsto_id.const_mul_atTop hP
  filter_upwards [hx.eventually (hu' P hp (T P) hn (ht P) (hs P hp)),
    hx.eventually (eventually_gt_atTop 0)] with X hb hX v hv
  obtain ⟨A,hsA,hA,he⟩ := hv
  let b := (∑ n ∈ annulus K (2*L) (P*X),
    markAt (T P) n * (weight .liouville n * A n)) / ((P:ℝ)*X)^dK
  have hn' : 0 < ((P:ℝ)*X)^dK := pow_pos hX _
  have hsmall : |b| ≤ ε/2 := by
    unfold b
    rw [abs_div,abs_of_pos hn',div_le_iff₀ hn']
    exact hb A hsA hA
  have hclose : |v| - |b| ≤ ε/2 := (abs_sub_abs_le_abs_sub v b).trans he
  linarith only [hclose,hsmall]

end SarnakK.OrdinaryLaw
