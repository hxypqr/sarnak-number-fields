module

public import SarnakK.HarmonicMarkTransfer
public import SarnakK.OuterBox

/-!
# A positive majorant for harmonic second moments

After taking the absolute square there is no need to count congruence
classes along the curved boundary of the annulus. Enclose it in one
translated coordinate cube and bound the harmonic weight from above.
The side of the cube can be chosen before the function or the moduli.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem outer_mark_box (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      ∃ (z : 𝓞 K) (N : ℕ), X ≤ (N : ℝ) ∧ (N : ℝ) ≤ B * X ∧
        annulus K L X ⊆ (cube e N).image (fun i => z + i) := by
  obtain ⟨Ω,hΩ,_,hsub⟩ := annulus_cover e L hL
  obtain ⟨M,hM,hb⟩ := hΩ.exists_pos_norm_le
  refine ⟨2 * (M + 1) + 3,by positivity,?_⟩
  filter_upwards [hsub,eventually_ge_atTop (1 : ℝ)] with X hs hx
  have hX := zero_lt_one.trans_le hx
  let m := ⌈(M + 1) * X⌉₊
  have hm : (M + 1) * X ≤ (m : ℝ) := Nat.le_ceil _
  have hm' : (m : ℝ) < (M + 1) * X + 1 := Nat.ceil_lt_add_one (by positivity)
  let z := e.symm (fun _ => -(m : ℤ))
  refine ⟨z,2*m+1,?_,?_,?_⟩
  · push_cast
    nlinarith [mul_pos hM hX]
  · push_cast
    linarith
  intro n hn
  have hp := hb _ ((mem_region e Ω hΩ hX n).mp (hs hn))
  refine Finset.mem_image.mpr ⟨n-z,?_,by abel⟩
  apply (mem_cube_coords e _ _).mpr
  intro j
  have ht : ‖(e n j : ℝ) / X‖ ≤ M := (pi_norm_le_iff_of_nonneg hM.le).mp hp j
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hX,div_le_iff₀ hX] at ht
  have ht' : |e n j| ≤ (m : ℤ) := by
    have ha : |(e n j : ℝ)| ≤ (m : ℝ) := ht.trans (by linarith)
    exact_mod_cast ha
  have he : e z j = -(m : ℤ) := by unfold z; rw [e.apply_symm_apply]
  rw [map_sub,Pi.sub_apply,he]
  obtain ⟨ha,hb'⟩ := abs_le.mp ht'
  omega

theorem harmonicMoment_box (e : Coordinates K) {L X : ℝ} (hL : 0 < L) (hX : 0 < X)
    {z : 𝓞 K} {N : ℕ} (hs : annulus K L X ⊆ (cube e N).image (fun i => z + i))
    (f : 𝓞 K → ℂ) :
    harmonicMoment (annulus K L X) f ≤
      (∑ n ∈ (cube e N).image (fun i => z+i), ‖f n‖ ^ 2) / (X / L) ^ dK := by
  let d := Module.finrank ℚ K
  have hm (n : 𝓞 K) (hn : n ∈ annulus K L X) : (X / L) ^ d ≤ ‖normN n‖ := by
    have hnorm : (Ideal.absNorm (Ideal.span {n}) : ℝ) = (|Algebra.norm ℚ (n : K)| : ℚ) := by
      rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, ← Int.cast_abs,
        Rat.cast_intCast, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [normN, Complex.norm_natCast, hnorm, ← InfinitePlace.prod_eq_abs_norm]
    calc
      _ = ∏ v : InfinitePlace K, (X / L) ^ v.mult := by
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => ?_
        apply pow_le_pow_left₀ (by positivity)
        rw [← InfinitePlace.norm_embedding_eq]
        exact ((mem_annulus.mp hn) _).1
  unfold harmonicMoment
  rw [Finset.sum_div]
  refine le_trans (b := ∑ n ∈ annulus K L X, ‖f n‖ ^ 2 / (X / L) ^ dK) ?_ ?_
  · exact Finset.sum_le_sum fun n hn =>
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (hm n hn)
  · exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

theorem moment_box_cost {d : ℕ} (hd : 0 < d) {B L X m U : ℝ}
    (hL : 0 < L) (hX : 0 < X) (hm : 0 ≤ m) (hU : 0 ≤ U) {N : ℕ}
    (hlo : X ≤ (N : ℝ)) (hhi : (N : ℝ) ≤ B * X) :
    ((N : ℝ) ^ d * m⁻¹ + (d : ℝ) * (2 * (N : ℝ)) ^ (d-1) * U) / (X/L) ^ d ≤
      (B * L) ^ d * (m⁻¹ + (d : ℝ) * 2 ^ (d-1) * U / X) := by
  have hp : (N : ℝ) ^ d / (X/L) ^ d ≤ (B * L) ^ d := by
    rw [← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < X / L)]
    exact hhi.trans_eq (by field_simp)
  have he : (d : ℝ) * (2 * (N : ℝ)) ^ (d-1) * U ≤
      (N : ℝ) ^ d * ((d : ℝ) * 2 ^ (d-1) * U / X) := by
    rw [← mul_div_assoc, le_div_iff₀ hX]
    calc
      _ ≤ (d : ℝ) * (2 * (N : ℝ)) ^ (d-1) * U * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hlo (by positivity)
      _ = _ := by
        have hn : (N : ℝ) ^ d = (N : ℝ) ^ (d-1) * N :=
          by rw [← pow_succ,Nat.sub_add_cancel hd]
        rw [mul_pow,hn]
        ring
  calc
    _ ≤ ((N : ℝ) ^ d * (m⁻¹ + (d : ℝ) * 2 ^ (d-1) * U / X)) / (X/L) ^ d := by
      rw [mul_add]
      exact div_le_div_of_nonneg_right (add_le_add le_rfl he) (by positivity)
    _ = ((N : ℝ) ^ d / (X/L) ^ d) * (m⁻¹ + (d : ℝ) * 2 ^ (d-1) * U / X) := by
      rw [div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)

end SarnakK.PrimeTransfer
