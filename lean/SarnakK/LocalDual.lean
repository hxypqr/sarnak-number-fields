module

public import SarnakK.DualCube
public import SarnakK.RealPairing
public import SarnakK.CubeCount

/-!
# A local test by a dual cube in a much larger ambient group

The increments live in the ring modulo 2H, whereas the test word is
confined to a box of side h. The small difference set saves the powers
of the ambient volume that would be lost in a dense estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped BigOperators Classical NumberField

private theorem sparse_scale (s : ℕ) {M X R P U V : ℝ}
    (hM : 0 < M) (hR : 0 ≤ R) (hRV : R ≤ V) (hP : 0 ≤ P)
    (hU : 0 ≤ U) (hPV : P ≤ U ^ (2^s : ℕ) * V ^ (s+1))
    (h : |X / M| ^ (2^s : ℕ) ≤ (R / M) ^ (2^s - (s+1)) * (P / M ^ (s+1))) :
    |X| ≤ U * V := by
  have hnat (t : ℕ) : t+1 ≤ 2^t := by
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ]; omega
  specialize hnat s
  have hV := hR.trans hRV
  rw [abs_div, abs_of_pos hM, div_pow, div_pow, div_mul_div_comm,
    ← pow_add, Nat.sub_add_cancel hnat, div_le_div_iff_of_pos_right (by positivity)] at h
  apply le_of_pow_le_pow_left₀ (by positivity : (2^s : ℕ) ≠ 0) (mul_nonneg hU hV)
  refine h.trans ((mul_le_mul (pow_le_pow_left₀ hR hRV _) hPV hP
    (pow_nonneg hV _)).trans_eq ?_)
  rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hnat, mul_pow]

private theorem cube_numerator_bound {G : Type} [AddCommGroup G]
    (B : Finset G) (s : ℕ) (hs : 0 < s) (f : G → ℝ)
    {V : ℝ} (hB : 0 < B.card) (hV : (B.card : ℝ) ≤ V) :
    (∑ p ∈ cubesIn B s, ∏ ω : Finset (Fin s), f (cubeVertex B s p ω)) ≤
      boxUniformity B s f ^ (2^s : ℕ) * V ^ (s+1) := by
  have hc : 0 < ((cubesIn B s).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (cubesIn_nonempty (Finset.card_pos.mp hB) s)
  have hk : ((cubesIn B s).card : ℝ) ≤ V ^ (s+1) := by
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hV (s+1))
    have h := Finset.card_le_univ (cubesIn B s)
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, ← pow_succ'] at h
    exact_mod_cast h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk
    (pow_nonneg (boxUniformity_nonneg B hs f) _))
  rw [boxUniformity_pow B hs, div_mul_cancel₀ _ hc.ne']

variable {K : Type} [Field K] [NumberField K]

theorem local_dual (e : Coordinates K) (s : ℕ) (hs : 0 < s) {h H : ℕ}
    (hh : 0 < h) (hle : h ≤ H) [Fintype (ModRing K (2*H))]
    (f : 𝓞 K → ℝ) (g : ModRing K (2*H) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    |𝔼 x ∈ cube e h, f x * dualCube s g (reduceMod K (2*H) x)| ≤
      (2 : ℝ)^Module.finrank ℚ K * boxUniformity (cube e h) s f := by
  let B := cube e h
  let ρ := (reduceMod K (2*H)).toAddMonoidHom
  have hB : PreservesDiff B ρ := preservesDiff_cube e (Nat.mul_le_mul_left 2 hle)
  let F (t) := (extendZero B ρ (fun x => (f x : ℂ)) t).re
  let u := e.symm (fun _ => (h : ℤ))
  let D := (cube e (2*h)).image (fun x => ρ (x - u))
  have hD : (D.card : ℝ) ≤ (2 : ℝ) ^ Module.finrank ℚ K * (B.card : ℝ) := by
    have hcard : D.card ≤ (cube e (2*h)).card := Finset.card_image_le
    refine (Nat.cast_le.mpr hcard).trans_eq ?_
    unfold B
    rw [card_cube, card_cube, mul_pow]
    norm_cast
  have supp (t) (ht : F t ≠ 0) : ∃ x ∈ B, ρ x = t := by
    apply extendZero_support (f := fun x => (f x : ℂ))
    intro hz
    exact ht (by simp only [F, hz, Complex.zero_re])
  have hd (x y) (hx : F x ≠ 0) (hy : F y ≠ 0) : x-y ∈ D := by
    obtain ⟨a, ha, rfl⟩ := supp x hx
    obtain ⟨b, hb, rfl⟩ := supp y hy
    refine Finset.mem_image.mpr ⟨a-b+u, ?_, by rw [add_sub_cancel_right, map_sub]⟩
    apply (mem_cube_coords e _ _).mpr
    intro j
    have h₁ := (mem_cube_coords e h _).mp ha j
    have h₂ := (mem_cube_coords e h _).mp hb j
    simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, u, e.apply_symm_apply]
    omega
  have hF : (fun t => (F t : ℂ)) = extendZero B ρ (fun x => (f x : ℂ)) := by
    funext t
    by_cases h' : ∃ x ∈ B, ρ x = t <;> simp [F, extendZero, h']
  have hk := sparse_dual s hs g hg F D hd
  have hp := gowersPower_extendZero_eq hB (s-1) f
  rw [show s-1+1 = s by omega, show s-1+2 = s+1 by omega] at hp
  rw [Fintype.expect_eq_sum_div_card, hF, hp] at hk
  have hpos : 0 < B.card := by unfold B; rw [card_cube]; positivity
  have hc : (B.card : ℝ) ≤ (2 : ℝ) ^ Module.finrank ℚ K * (B.card : ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
  have hbound := sparse_scale s (by positivity) (Nat.cast_nonneg _) hD
    (cube_sum_nonneg B hs f) (boxUniformity_nonneg B hs f)
    (cube_numerator_bound B s hs f hpos hc) hk
  change |𝔼 x ∈ B, f x * dualCube s g (ρ x)| ≤ _
  rw [Finset.expect_eq_sum_div_card, real_zero_pairing hB f (dualCube s g), abs_div,
    abs_of_nonneg (Nat.cast_nonneg B.card : (0:ℝ) ≤ _), div_le_iff₀ (by positivity)]
  exact hbound.trans_eq (by unfold B; ring)

end SarnakK
