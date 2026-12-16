module

public import SarnakK.CharBridgeMass

/-! # Dominating the smoothing error by the original marked measure -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

variable {d i u j : ℕ} {A : BallSupply K} {w : ContDiffBump (1 : mixedEmbedding.mixedSpace K)}
  {η : MulChar (labelRing K d) ℂ} {P : Finset (𝓞 K)} {F : 𝓞 K → ℂ}
  {L X Y : ℝ}

set_option maxHeartbeats 1200000 in
theorem product_abs_measure (hL : 0 < L) (hX : 0 < X) (hY : Y = X / ((2^u:ℕ):ℝ))
    (hp : P ⊆ A.T (2^i)) (hi : i < u) (hm : 0 < smoothMass A w u)
    (j : ℕ) (e : 𝓞 K → ℝ) (he : ∀ n, 0 ≤ e n) :
    (∑ m ∈ annulus K L Y, ∑ q ∈ A.T (2^u), ‖orderedMass P j m‖ *
      (smoothWeight w u q / smoothMass A w u) * e (m*q)) ≤
    ∑ n ∈ annulus K (2*L) X, ‖level P (smoothMark A w u) j n‖ * e n := by
  let g (q n : 𝓞 K) := ‖orderedMass P j n‖ * (smoothWeight w u q / smoothMass A w u) * e n
  have hg (q n : 𝓞 K) : 0 ≤ g q n := mul_nonneg (mul_nonneg (norm_nonneg _)
    (div_nonneg (smoothWeight_bounds w u q).1 hm.le)) (he n)
  have hr (n : 𝓞 K) (hn : n ∈ annulus K (2*L) X) :
      ‖level P (smoothMark A w u) j n‖ * e n =
        ∑ q ∈ A.T (2^u), if q ∣ n then g q n else 0 := by
    rw [norm_level_smoothMark hm (band_point_ne (by positivity) hX hn),Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by split <;> simp [g]
  conv_rhs => rw [Finset.sum_congr rfl hr,Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq' := (prime_sign (A.bounds _ _ hq).1).1
  rw [← Finset.sum_filter]
  calc
    _ = ∑ n ∈ (annulus K L Y).image (fun m => m*q), g q n := by
      rw [Finset.sum_image (fun _ _ _ _ h => mul_right_cancel₀ hq' h)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_comm m q]
      unfold g
      rw [orderedMass_dyadic_mul hp hi.ne hq]
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hg q n)
      intro n hn
      obtain ⟨m,hmm,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_filter.mpr ⟨band_dyadic_product hL hX hY hmm hq,dvd_mul_left q m⟩

theorem product_abs_bound (hL : 0 < L) (hX : 0 < X) (hY : Y = X / ((2^u:ℕ):ℝ))
    (hp : P ⊆ A.T (2^i)) (hi : i < u) (hm : 0 < smoothMass A w u)
    (hd : 0 < d) (hs : d ≤ 2^i) (hF : EigenResidue η F) (j : ℕ)
    (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (c : LowerCutoff K L)
    (e : 𝓞 K → ℝ) (he : ∀ n, 0 ≤ e n) :
    (∑ m ∈ annulus K (2*L) Y, ∑ q ∈ A.T (2^u),
      ‖secondAtom P j F σ t c.W Y m‖ * ‖firstAtom A w u η σ t q‖ * e (m*q)) ≤
    (∑ n ∈ annulus K (2*(2*L)) X, ‖level P (smoothMark A w u) j n‖ * e n) / X^dK := by
  have hy : 0 < Y := by rw [hY]; positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (product_abs_measure (by positivity) hX hY hp hi hm j e he) (by positivity))
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun m hm' => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun q hq => ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (secondAtom_abs hy hF P j σ t c m) (norm_nonneg _)) (he _)).trans_eq ?_
  rw [firstAtom_abs hm η σ t hi hd hs hq,hY,div_pow]
  field_simp

end SarnakK.PrimeTransfer
