module

public import SarnakK.RaisingBridgeTransfer

/-!
# Restoring the harmonic norm on disjoint sampled blocks

A relative bound on the variation of the harmonic weight transports
every comparison of two words. The cost is the relative error times
the frozen mass times the mean of the absolute products.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

structure HarmonicGrid (K : Type) [Field K] [NumberField K] {X : Type}
    (V : Type) [Fintype V] (p : X → ℝ) (s δ : ℝ) where
  site : X → V → 𝓞 K
  inj : Function.Injective (fun i : X × V => site i.1 i.2)
  scale : 0 ≤ s
  error : 0 ≤ δ
  variation : ∀ x v, |(OrdinaryLaw.mass (site x v))⁻¹ - s * p x / Fintype.card V| ≤
    δ * (s * p x / Fintype.card V)

variable {K : Type} [Field K] [NumberField K] {X V : Type} [Fintype X] [Fintype V]
    {p : X → ℝ} {s δ : ℝ} (G : HarmonicGrid K V p s δ)

def HarmonicGrid.covers (a : 𝓞 K → ℂ) : Prop :=
  ∀ n, a n ≠ 0 → ∃ x v, G.site x v = n

def HarmonicGrid.read (a : 𝓞 K → ℂ) (x : X) (v : V) := a (G.site x v)

theorem HarmonicGrid.sum (a b : 𝓞 K → ℂ) (hb : G.covers b) :
    testCross a b =
    ∑ x, ∑ v, (OrdinaryLaw.mass (G.site x v))⁻¹ * coordCross (G.read a x v) (G.read b x v) := by
  let f (i : X × V) := G.site i.1 i.2
  unfold testCross
  rw [tsum_eq_sum (s := Finset.univ.image f) ?_, Finset.sum_image G.inj.injOn,
    Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
    rw [div_eq_mul_inv,mul_comm]
    rfl
  intro n hn
  have hz : b n = 0 := by
    by_contra h
    obtain ⟨x,v,he⟩ := hb n h
    exact hn (Finset.mem_image.mpr ⟨(x,v),Finset.mem_univ _,he⟩)
  simp [hz]

omit [Fintype X] in
theorem HarmonicGrid.cell_error (a b : 𝓞 K → ℂ) (x : X) (v : V) :
    |(OrdinaryLaw.mass (G.site x v))⁻¹ * coordCross (G.read a x v) (G.read b x v) -
      (s * p x / Fintype.card V) * coordCross (G.read a x v) (G.read b x v)| ≤
    δ * (s * p x / Fintype.card V) * (‖G.read a x v‖ * ‖G.read b x v‖) := by
  rw [← sub_mul,abs_mul]
  exact mul_le_mul (G.variation x v) (coordCross_abs _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (G.variation x v))

set_option maxHeartbeats 900000 in
theorem HarmonicGrid.restore [Nonempty V] (hp : ∀ x, 0 < p x) (h1 : ∑ x, p x = 1)
    (a b : 𝓞 K → ℂ) (hb : G.covers b) {M : ℝ}
    (hM : ∀ x, ∑ v, ‖G.read a x v‖ * ‖G.read b x v‖ ≤ M * Fintype.card V) :
    |testCross a b - s * ∑ x, p x * blockCross (G.read a x) (G.read b x)| ≤ δ * s * M := by
  have hV : 0 < (Fintype.card V : ℝ) := by positivity
  have he : s * ∑ x, p x * blockCross (G.read a x) (G.read b x) =
      ∑ x, ∑ v, (s * p x / Fintype.card V) * coordCross (G.read a x v) (G.read b x v) := by
    simp only [blockCross,Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [he,G.sum a b hb,← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ x, p x * (δ * s * M) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _)
        (le_trans (Finset.sum_le_sum fun v _ => G.cell_error a b x v) ?_)
      rw [← Finset.mul_sum]
      have hn := mul_nonneg G.error (div_nonneg (mul_nonneg G.scale (hp x).le) hV.le)
      refine le_trans (mul_le_mul_of_nonneg_left (hM x) hn) (le_of_eq ?_)
      field_simp
    _ = _ := by rw [← Finset.sum_mul,h1,one_mul]

end SarnakK.PrimeTransfer
