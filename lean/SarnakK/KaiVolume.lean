module

public import SarnakK.KaiNormalization

/-!
# From a volume main term to averages on affine lattice domains

The input specializes the form of the asymptotic in Kai, Theorem 12.1
and Remark 12.2, to the cube forms and two independent copies of one
vertex. Only the little-o remainder for each fixed class is needed here.

An application must exhibit the real convex domains whose integral points
are the specified finsets, verify the coefficient and box bounds at scale
N, and supply the geometric comparison with volume. These requirements
depend on the actual windows. The proof below verifies the kernel indices,
carries the volume and error through normalization, and treats the product
domain at twice the dimension.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses
open KaiForms Filter Topology
open scoped Classical BigOperators NumberField

/-- S is the weighted count, V the coordinate volume, D the number of
points, and L the scale of the error term before the little-o saving. -/
theorem mean_of_volume_error (S V D L : ℝ → ℝ) {A C : ℝ}
    (hC : 0 < C) (hL : ∀ᶠ R in atTop, 0 < L R)
    (hd : ∀ᶠ R in atTop, L R ≤ C * D R)
    (hv : Tendsto (fun R => V R / D R) atTop (𝓝 1))
    (h : Tendsto (fun R => (S R - V R * A) / L R) atTop (𝓝 0)) :
    Tendsto (fun R => S R / D R) atTop (𝓝 A) := by
  have herr : Tendsto (fun R => (S R - V R * A) / D R) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hL, hd, Metric.tendsto_nhds.mp h (ε / C) (by positivity)]
      with R hp hsize he
    have hD : 0 < D R := pos_of_mul_pos_right (hp.trans_le hsize) hC.le
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp, div_lt_div_iff₀ hp hC] at he
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hD, div_lt_iff₀ hD]
    apply lt_of_mul_lt_mul_right _ hC.le
    exact he.trans_le ((mul_le_mul_of_nonneg_left hsize hε.le).trans_eq (by ring))
  have hsum := herr.add (hv.mul_const A)
  rw [zero_add, one_mul] at hsum
  refine hsum.congr' (Eventually.of_forall fun R => ?_)
  dsimp only
  rw [div_mul_eq_mul_div, ← add_div, sub_add_cancel]

variable {m : ℕ}
variable (K : Type) [Field K] [NumberField K]

/-- Interior geometric estimates, with dimension D(m+1) in integral
coordinates. The volume here is that of the domain after the substitution
of the residue class. -/
def KaiVolumeGeometry (B : ℝ → Finset (𝓞 K)) (w : ℕ)
    (b : CubeSpace (𝓞 K) m) (N : ℝ → ℕ) (V : ℝ → ℝ) : Prop :=
  Tendsto N atTop atTop ∧
  Tendsto (fun R => V R / (latticeDomain K (B R) w b).card) atTop (𝓝 1) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop,
    (N R : ℝ) ^ (Module.finrank ℚ K * (m+1)) ≤ C * (latticeDomain K (B R) w b).card

def latticeSum (B : Finset (𝓞 K)) (w : ℕ) (S : Finset (Finset (Fin m)))
    (b : CubeSpace (𝓞 K) m) : ℝ :=
  ∑ z ∈ latticeDomain K B w b, ∏ v ∈ S,
    principalMangoldt (vertex (𝓞 K) v (b + (classModulus w : 𝓞 K) • z))

def pairSum (B : Finset (𝓞 K)) (w : ℕ) (v : Finset (Fin m))
    (b : CubeSpace (𝓞 K) m) : ℝ :=
  let D := latticeDomain K B w b
  let f (z : CubeSpace (𝓞 K) m) :=
    principalMangoldt (vertex (𝓞 K) v (b + (classModulus w : 𝓞 K) • z))
  ∑ z ∈ D ×ˢ D, f z.1 * f z.2

/-- The affine linear parts on the two independent variable blocks. -/
def PairIndex (w : ℕ) (v : Finset (Fin m)) : Prop :=
  let E := CubeSpace (𝓞 K) m
  let f := vertex (𝓞 K) v
  let l := f.comp (LinearMap.fst (𝓞 K) E E)
  let r := f.comp (LinearMap.snd (𝓞 K) E E)
  HasIndex K (classModulus w) l r ∧ HasIndex K (classModulus w) r l

/-- Fixed-class volume estimates supplied by the cited result after
checking its geometric hypotheses. The second estimate uses V² and twice
the ambient dimension. Neither estimate is uniform in the sieve cutoff. -/
def KaiVolumeCounts (B : ℝ → Finset (𝓞 K)) (w : ℕ)
    (b : CubeSpace (𝓞 K) m) (N : ℝ → ℕ) (V : ℝ → ℝ) : Prop :=
  (∀ S : Finset (Finset (Fin m)), 2 ≤ S.card →
    2 ≤ Module.finrank ℚ K * (m+1) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      HasIndex K (classModulus w) (vertex (𝓞 K) u) (vertex (𝓞 K) v)) →
    Tendsto (fun R =>
      (latticeSum K (B R) w S b - V R * ((NumberField.dedekindZeta_residue K)⁻¹ ^ S.card *
        (∏' p, latticeFactor K w S b p))) /
        (N R : ℝ) ^ (Module.finrank ℚ K * (m+1))) atTop (𝓝 0)) ∧
  (∀ v : Finset (Fin m), 2 ≤ (Module.finrank ℚ K * (m+1)) * 2 → PairIndex K w v →
    Tendsto (fun R =>
      (pairSum K (B R) w v b - V R ^ 2 * ((NumberField.dedekindZeta_residue K)⁻¹ ^ 2 *
        (∏' p, pairFactor K w v b p))) /
        (N R : ℝ) ^ ((Module.finrank ℚ K * (m+1)) * 2)) atTop (𝓝 0))

def KaiVolumeInput (B : ℝ → Finset (𝓞 K)) (m : ℕ) : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ b : CubeSpace (𝓞 K) m,
    ∃ (N : ℝ → ℕ) (V : ℝ → ℝ),
      KaiVolumeGeometry K B w b N V ∧ KaiVolumeCounts K B w b N V

theorem kaiAverageInput_of_volume (B : ℝ → Finset (𝓞 K)) (m : ℕ)
    (h : KaiVolumeInput K B m) : KaiAverageInput K B m := by
  intro w hw
  have hD : 0 < Module.finrank ℚ K := Module.finrank_pos
  constructor
  · intro S hs b
    obtain ⟨N,V,⟨hN,hv,C,hC,hsize⟩,hmany,_⟩ := h w hw b
    have hm : 0 < m := by
      have hcard : S.card ≤ 2 ^ m := by
        simpa only [Fintype.card_finset, Fintype.card_fin] using Finset.card_le_univ S
      by_contra! hm
      have hz : (2 : ℕ) ^ m = 1 := by rw [show m = 0 by omega, pow_zero]
      omega
    have hdim : 2 ≤ Module.finrank ℚ K * (m+1) := by
      simpa only [one_mul] using Nat.mul_le_mul (show 1 ≤ Module.finrank ℚ K from hD)
        (show 2 ≤ m+1 by omega)
    have herr := hmany S hs hdim (fun _ _ _ _ huv => cube_index K (classModulus_pos w) huv)
    have hpos : ∀ᶠ R in atTop, 0 < (N R : ℝ) ^ (Module.finrank ℚ K * (m+1)) := by
      filter_upwards [hN.eventually (eventually_gt_atTop 0)] with R hR
      positivity
    have ht := mean_of_volume_error _ _ _ _ hC hpos hsize hv herr
    simpa only [latticeAverage, Finset.expect_eq_sum_div_card, latticeSum] using ht
  · intro v b
    obtain ⟨N,V,⟨hN,hv,C,hC,hsize⟩,_,hpair⟩ := h w hw b
    have hdim : 2 ≤ (Module.finrank ℚ K * (m+1)) * 2 := by
      have hbase : 1 ≤ Module.finrank ℚ K * (m+1) := Nat.mul_pos hD (Nat.succ_pos _)
      omega
    have herr := hpair v hdim (one_vertex_index K (classModulus_pos w) v)
    have hpos : ∀ᶠ R in atTop,
        0 < (N R : ℝ) ^ ((Module.finrank ℚ K * (m+1)) * 2) := by
      filter_upwards [hN.eventually (eventually_gt_atTop 0)] with R hR
      positivity
    have hbound : ∀ᶠ R in atTop, (N R : ℝ) ^ ((Module.finrank ℚ K * (m+1)) * 2) ≤
        C ^ 2 * ((latticeDomain K (B R) w b).card : ℝ) ^ 2 := by
      filter_upwards [hsize] with R hR
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hR 2
    have hv' : Tendsto (fun R => V R ^ 2 / ((latticeDomain K (B R) w b).card : ℝ) ^ 2)
        atTop (𝓝 1) := by
      simpa only [div_pow, one_pow] using hv.pow 2
    have ht := mean_of_volume_error _ _ _ _ (sq_pos_of_pos hC) hpos hbound hv' herr
    simpa only [pairAverage, Finset.expect_eq_sum_div_card, pairSum,
      Finset.card_product, Nat.cast_mul, sq] using ht

end SarnakK.PrimeClasses
