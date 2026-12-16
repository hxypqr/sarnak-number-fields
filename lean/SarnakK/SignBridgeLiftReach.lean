module

public import SarnakK.SignBridgeLiftAccessible
public import SarnakK.SignBridgeLiftToll
public import SarnakK.SignBridgeLiftFans

/-!
# Projected cardinal form of the reachability loss estimate
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype P] {S I : Finset V} {G H : Graph ↥I P}
    {M N : ℝ}

variable {χ : P → ℕ} {R : ℕ → Point ↥I P → Point ↥I P → Prop}
    {L : Point ↥I P → Point ↥I P → Prop} {W k J m r j b d : ℕ} {c : P}
    {X : ↥I → Finset ℕ} {σ t₀ t β C ε δ : ℝ}
    {U V' : Finset ↥S} {Z : ℕ → Finset ↥S}

set_option maxHeartbeats 950000 in
theorem Simple.reach_loss (h : Simple G)
    (F : Fee (Fintype.card P) W k J b d σ t₀ t β C ε δ) (hM : 0 < M)
    (hs : S ⊆ I) (hg : OnVertices G ((Z 4).image Subtype.val))
    (hr : LiftRegion (1/M) σ t₀ t β (labelKernel G projected S M (Fintype.card P)) U V' Z)
    (E : ↥S → ↥S → ℝ)
    (hdom : ∀ x y, labelKernel G projected S M (Fintype.card P) x y ≤ C + E x y)
    (hE : ∀ f : ↥S → ℝ, |1/M * ∑ x, f x * step (1/M) E f x| ≤ ε * (1/M * ∑ x, f x^2))
    {K : Graph ↥I P} (hH : H ⊆ G) (hK : K ⊆ G)
    (hh : ((G \ H).card:ℝ) ≤ F.η*M*(Fintype.card P:ℝ)^2)
    (hk : ((G \ K).card:ℝ) ≤ F.μ*M*(Fintype.card P:ℝ)^2)
    {A : Finset ↥S} (ha : A ⊆ U) (hsize : σ ≤ mass (1/M) A) :
    ((G \ induced K projected
      ((accessible H K M (Fintype.card P) A (Z 4)).image Subtype.val)).card:ℝ)
      ≤ δ*M*(Fintype.card P:ℝ)^2 := by
  have ht := hg.weaken (image_sub _)
  have hf := (kernel_missing ht hH hM F.primes _).mpr hh
  have hw := (kernel_missing ht hK hM F.primes _).mpr hk
  apply (kernel_missing (H := induced K projected
    ((accessible H K M (Fintype.card P) A (Z 4)).image Subtype.val)) ht (Finset.Subset.trans (Finset.filter_subset _ _) hK)
    hM F.primes δ).mp
  rw [kernel_induced]
  refine le_trans ?_ F.weak
  exact lift_deletion hM F.primes rfl F.left F.degree F.cap F.error F.absorb
    _ _ E (labelKernel_symm _ _ _ h.symmetric M _) (h.rows ht hs hM F.primes)
    (labelKernel_nonneg _ projected S hM _) (kernel_mono projected S hK hM _) hw hdom hE
    (labelsOn H projected S) (kernel_mono projected S hH hM _)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf (by norm_num)) F.strong)
    A U V' Z hr ha hsize (hg.mono hK).support

end SarnakK.SimLift
