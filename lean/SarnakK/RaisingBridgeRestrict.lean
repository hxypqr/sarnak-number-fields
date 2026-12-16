module

public import SarnakK.RaisingBridgeFrame

/-!
# Restricting a harmonic grid to selected addresses

Renormalize the sampling law and multiply the total scale by the
retained probability. Frozen site weights are unchanged and the
density loss is the reciprocal of the retained probability.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


variable {X I V : Type} [Fintype I] [Fintype V] {p : X → ℝ} {s δ : ℝ}

def retainedProb (p : X → ℝ) (f : I → X) := ∑ i, p (f i)

def restrictProb (p : X → ℝ) (f : I → X) (i : I) := p (f i) / retainedProb p f

theorem restrictProb_sum {f : I → X} (ha : 0 < retainedProb p f) :
    ∑ i, restrictProb p f i = 1 := by
  simp only [restrictProb,← Finset.sum_div]
  exact div_self ha.ne'

theorem sum_at_embedding [Fintype X] {f : I → X} (hf : Function.Injective f)
    (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) : ∑ i, g (f i) ≤ ∑ x, g x := by
  rw [← Finset.sum_image hf.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hg x)

theorem ProductDensity.restrict [Fintype X] {D : Type} [Fintype D] {R : D → Type}
    [∀ d, Fintype (R d)] {b : ∀ d, X → R d} {u : ∀ d, R d → ℝ} {H c : ℝ}
    (h : ProductDensity p b u H) {f : I → X} (hf : Function.Injective f)
    (hp : ∀ x, 0 ≤ p x) (hc : 0 < c) (hH : 0 ≤ H) (ha : c ≤ retainedProb p f) :
    ProductDensity (restrictProb p f) (fun d i => b d (f i)) u (H/c) := by
  intro g hg hu
  let k (x : X) := p x * ∏ d, g d (b d x)
  have hk (x : X) : 0 ≤ k x := mul_nonneg (hp _)
    (Finset.prod_nonneg fun d _ => hg d _)
  simp only [restrictProb,div_mul_eq_mul_div,← Finset.sum_div]
  exact (div_le_div_of_nonneg_right
    ((sum_at_embedding hf k hk).trans (h g hg hu)) (hc.le.trans ha)).trans
    (div_le_div_of_nonneg_left hH hc ha)

def HarmonicGrid.restrict (G : HarmonicGrid K V p s δ) {f : I → X}
    (hf : Function.Injective f) (ha : 0 < retainedProb p f) :
    HarmonicGrid K V (restrictProb p f) (s*retainedProb p f) δ where
  site i v := G.site (f i) v
  inj := by
    rintro ⟨i,v⟩ ⟨j,w⟩ he
    have eq : (f i,v) = (f j,w) := G.inj he
    exact Prod.ext (hf (congrArg Prod.fst eq)) (congrArg (fun q : X × V => q.2) eq)
  scale := mul_nonneg G.scale ha.le
  error := G.error
  variation := by
    intro i v
    rw [restrictProb, mul_assoc s, mul_div_cancel₀ _ ha.ne']
    exact G.variation (f i) v

end SarnakK.PrimeTransfer
