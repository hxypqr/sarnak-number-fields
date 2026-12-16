module

public import SarnakK.Local
public import SarnakK.PrimeTransfer
public import SarnakK.ResidueRays

/-!
# Support after lowering a test by a prime box

An archimedean neighbourhood of one bounds all the embedding norms.
Dividing by an element at scale n then sends the original annulus to
a fixed enlargement at scale X/n. The finite set `preimages` can also
contain zero because `quotient` returns zero on a failed divisibility
test. The pairing with a lowered test has no such extra contribution.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Filter Topology NumberField SarnakK.Frequency
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

def dyadicWindow (K : Type) [Field K] [NumberField K] : Set (mixedEmbedding.mixedSpace K) :=
  {x | ∀ w : InfinitePlace K, mixedEmbedding.normAtPlace w x ∈ Set.Ioo (1 / 2 : ℝ) 2}

theorem dyadicWindow_mem_nhds (K : Type) [Field K] [NumberField K] :
    dyadicWindow K ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K) := by
  have hw (w : InfinitePlace K) :
      mixedEmbedding.normAtPlace w ⁻¹' Set.Ioo (1 / 2 : ℝ) 2 ∈
        𝓝 (1 : mixedEmbedding.mixedSpace K) := by
    apply (mixedEmbedding.continuous_normAtPlace w).continuousAt.preimage_mem_nhds
    rw [map_one]
    exact Ioo_mem_nhds (by norm_num) (by norm_num)
  have h : ∀ᶠ x in 𝓝 (1 : mixedEmbedding.mixedSpace K),
      ∀ w ∈ (Finset.univ : Finset (InfinitePlace K)),
        mixedEmbedding.normAtPlace w x ∈ Set.Ioo (1 / 2 : ℝ) 2 :=
    (eventually_all_finset _).mpr fun w _ => hw w
  exact mem_of_superset h fun _ hx w => hx w (Finset.mem_univ w)

theorem scaled_arch_bounds {n : ℕ} (hn : 0 < n) {p : 𝓞 K}
    (hp : (n : ℝ)⁻¹ • arch K p ∈ dyadicWindow K) (φ : K →+* ℂ) :
    (n : ℝ) / 2 ≤ ‖φ (p : K)‖ ∧ ‖φ (p : K)‖ ≤ 2 * n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw := hp (InfinitePlace.mk φ)
  change mixedEmbedding.normAtPlace (InfinitePlace.mk φ)
    ((n : ℝ)⁻¹ • mixedEmbedding K (p : K)) ∈ Set.Ioo (1 / 2 : ℝ) 2 at hw
  rw [mixedEmbedding.normAtPlace_smul, abs_of_pos (inv_pos.mpr hn'),
    mixedEmbedding.normAtPlace_apply, InfinitePlace.apply, ← div_eq_inv_mul] at hw
  refine ⟨?_, (div_le_iff₀ hn').mp hw.2.le⟩
  linarith only [(le_div_iff₀ hn').mp hw.1.le]

private theorem window_ne_zero {n : ℕ} (hn : 0 < n) {p : 𝓞 K}
    (hp : (n : ℝ)⁻¹ • arch K p ∈ dyadicWindow K) : p ≠ 0 := by
  let φ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hu := (half_pos hn').trans_le (scaled_arch_bounds hn hp φ).1
  intro he
  simpa [he] using hu

theorem dyadic_mem_annulus_of_mul {n : ℕ} (hn : 0 < n) {L X : ℝ} (hL : 0 < L)
    {p m : 𝓞 K} (hp : (n : ℝ)⁻¹ • arch K p ∈ dyadicWindow K)
    (hm : p * m ∈ annulus K (2 * L) X) :
    m ∈ annulus K (4 * L) (X / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine mem_annulus.mpr fun φ => ?_
  have h := (mem_annulus.mp hm) φ
  have he : φ ((p * m : 𝓞 K) : K) = φ (p : K) * φ (m : K) := by
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]
  rw [he, norm_mul] at h
  obtain ⟨hlo, hhi⟩ := scaled_arch_bounds hn hp φ
  constructor
  · calc
      X / n / (4 * L) = X / (2 * L) / (2 * n) := by field_simp <;> ring
      _ ≤ ‖φ (m : K)‖ := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n), mul_comm ‖φ (m : K)‖]
        exact h.1.trans (mul_le_mul_of_nonneg_right hhi (norm_nonneg _))
  · calc
      ‖φ (m : K)‖ ≤ 2 * L * X / ((n : ℝ) / 2) := by
        rw [le_div_iff₀ (half_pos hn'), mul_comm ‖φ (m : K)‖]
        exact (mul_le_mul_of_nonneg_right hlo (norm_nonneg _)).trans h.2
      _ = 4 * L * (X / n) := by field_simp <;> ring

variable (T : ℕ → Finset (𝓞 K))
  (hT : ∀ n, ∀ p ∈ T n, (n : ℝ)⁻¹ • arch K p ∈ dyadicWindow K)
  {n : ℕ} (hn : 0 < n) {L X : ℝ} (hL : 0 < L)

include hT hn hL

theorem dyadic_preimages_subset :
    preimages (T n) (annulus K (2 * L) X) ⊆ insert 0 (annulus K (4 * L) (X / n)) := by
  intro m hm
  obtain ⟨p, hp, hpre⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hpre
  by_cases hd : p ∣ x
  · refine Finset.mem_insert.mpr (Or.inr (dyadic_mem_annulus_of_mul hn hL (hT n p hp) ?_))
    have he : p * quotient p x = x := by
      rw [quotient, dite_eq_left hd]
      exact (Classical.choose_spec hd).symm
    rw [he]
    exact hx
  · simp [quotient, hd]

theorem dyadic_preimages_erase :
    (preimages (T n) (annulus K (2 * L) X)).erase 0 ⊆ annulus K (4 * L) (X / n) := by
  intro m hm
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hm
  exact (Finset.mem_insert.mp (dyadic_preimages_subset T hT hn hL hmem)).resolve_left hne

theorem dyadic_lower_support (A : 𝓞 K → ℂ) (hA : ∀ x ∉ annulus K (2 * L) X, A x = 0) :
    ∀ m ∉ annulus K (4 * L) (X / n), lower (T n) A m = 0 := by
  intro m hm
  refine Finset.sum_eq_zero fun p hp => ?_
  have hout : p * m ∉ annulus K (2 * L) X :=
    fun h => hm (dyadic_mem_annulus_of_mul hn hL (hT n p hp) h)
  rw [hA _ hout, neg_zero, zero_div]

/-- Replace the preimage set in the pairing by the full new annulus.
The support hypothesis is exactly the vanishing test used in the
dyadic mark transfer, and applies to the lowered observable. -/
theorem dyadic_harmonic (W G : 𝓞 K → ℂ)
    (hG : ∀ m, (∀ p ∈ T n, p * m ∉ annulus K (2 * L) X) → G m = 0) :
    harmonic (preimages (T n) (annulus K (2 * L) X)) W G =
      harmonic (annulus K (4 * L) (X / n)) W G := by
  let D := preimages (T n) (annulus K (2 * L) X)
  let R := annulus K (4 * L) (X / n)
  have hR (m : 𝓞 K) (hm : m ∉ R) : G m = 0 :=
    hG m fun p hp h => hm (dyadic_mem_annulus_of_mul hn hL (hT n p hp) h)
  have hD (m : 𝓞 K) (hm : m ∉ D) : G m = 0 := by
    refine hG m fun p hp h => hm (Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩)
    exact Finset.mem_image.mpr ⟨p * m, h, quotient_mul (window_ne_zero hn (hT n p hp)) m⟩
  unfold harmonic
  calc
    _ = ∑ m ∈ D ∩ R, W m * G m / normN m := by
      symm
      refine Finset.sum_subset (show D ∩ R ⊆ D from Finset.inter_subset_left) ?_
      intro m hm h
      rw [hR m (fun h' => h (Finset.mem_inter.mpr ⟨hm, h'⟩)), mul_zero, zero_div]
    _ = _ := by
      refine Finset.sum_subset (show D ∩ R ⊆ R from Finset.inter_subset_right) ?_
      intro m hm h
      rw [hD m (fun h' => h (Finset.mem_inter.mpr ⟨h', hm⟩)), mul_zero, zero_div]

end SarnakK.PrimeTransfer
