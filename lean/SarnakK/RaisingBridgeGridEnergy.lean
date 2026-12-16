module

public import SarnakK.RaisingBridgeWrite

/-!
# Mean-square approximation on a grid

A probability-normalized mean-square error on every block transports
to the harmonic window with the total block mass and the maximal
relative variation. The variation multiplies the approximation error.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {X V : Type} [Fintype V]
    {p : X → ℝ} {s δ : ℝ} (G : HarmonicGrid K V p s δ)

theorem HarmonicGrid.upper (x : X) (v : V) :
    (OrdinaryLaw.mass (G.site x v))⁻¹ ≤ (1+δ) * (s * p x / Fintype.card V) := by
  have h := (abs_le.mp (G.variation x v)).2
  rw [add_mul,one_mul]
  linarith only [h]

theorem HarmonicGrid.covers_sub {a b : 𝓞 K → ℂ} (ha : G.covers a) (hb : G.covers b) :
    G.covers (a-b) := by
  intro n hn
  by_cases h : a n = 0
  · exact hb n (fun he => hn (by rw [Pi.sub_apply,h,he,sub_zero]))
  exact ha n h

theorem HarmonicGrid.covers_sum {D : Type} (S : Finset D) (w : D → ℝ)
    (a : D → 𝓞 K → ℂ) (h : ∀ d ∈ S, G.covers (a d)) :
    G.covers (∑ d ∈ S, w d • a d) := by
  intro n hn
  by_contra hc
  apply hn
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hz : a d n = 0 := Classical.byContradiction fun ht => hc (h d hd n ht)
  rw [Pi.smul_apply,hz,smul_zero]

theorem HarmonicGrid.energy [Fintype X] [Nonempty V]
    (hp : ∀ x, 0 < p x) (h1 : ∑ x, p x = 1)
    {S : Finset (𝓞 K)} (hS : ∀ x v, G.site x v ∈ S)
    {a : 𝓞 K → ℂ} (ha : G.covers a) {t : ℝ}
    (h : ∀ x, ∑ v, ‖G.read a x v‖ ^ 2 ≤ t * Fintype.card V) :
    harmonicMoment S a ≤ (1+δ) * s * t := by
  have hs (n : 𝓞 K) (hn : n ∉ S) : a n = 0 := by
    by_contra he
    obtain ⟨x,v,rfl⟩ := ha n he
    exact hn (hS x v)
  have hV : 0 < (Fintype.card V : ℝ) := by positivity
  rw [← energy_on_support a S hs,← testCross_self,G.sum a a ha]
  simp only [coordCross_self]
  calc
    _ ≤ ∑ x, p x * ((1+δ) * s * t) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hn := mul_nonneg (add_nonneg zero_le_one G.error)
        (div_nonneg (mul_nonneg G.scale (hp x).le) hV.le)
      calc
        _ ≤ ∑ v, ((1+δ) * (s * p x / Fintype.card V)) * ‖G.read a x v‖ ^ 2 :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (G.upper x v) (sq_nonneg _)
        _ ≤ ((1+δ) * (s * p x / Fintype.card V)) * (t * Fintype.card V) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (h x) hn
        _ = _ := by field_simp
    _ = _ := by rw [← Finset.sum_mul,h1,one_mul]

end SarnakK.PrimeTransfer
