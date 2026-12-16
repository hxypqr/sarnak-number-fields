module

public import SarnakK.KaiKSurvive
public import SarnakK.KaiKEulerPairs

/-!
# Failure probabilities on affine residue cubes

At primes dividing the common modulus the local test is constant.
All other primes see a uniformly translated and scaled cube.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators

variable (K : Type) [Field K] [NumberField K] {m : ℕ}
local notation "dK" => Module.finrank ℚ K

variable (w : ℕ) (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m)


private theorem affine_average {R : Type} [CommRing R] [Fintype R] {d : R} (hd : IsUnit d)
    (b : CubeSpace R m) (f : CubeSpace R m → ℝ) :
    (𝔼 y, f (b + d • y)) = 𝔼 y, f y := by
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hd
  let e : CubeSpace R m ≃ CubeSpace R m :=
    { toFun := fun z => b + d • z
      invFun := fun z => u • (z - b)
      left_inv := by
        intro z
        change u • (b + d • z - b) = z
        rw [add_sub_cancel_left,smul_smul,mul_comm u d,hu,one_smul]
      right_inv := by
        intro z
        change b + d • (u • (z - b)) = z
        rw [smul_smul,hu,one_smul]
        abel }
  exact Fintype.expect_equiv e _ _ fun _ => rfl

private theorem failure_average {R : Type} [CommRing R] [Fintype R]
    (S : Finset (Finset (Fin m))) :
    (𝔼 y : CubeSpace R m, (1 - ∏ v ∈ S, (1 - bad (form v y)))) ≤
      (S.card:ℝ) * density R := by
  have hn (x : R) : 0 ≤ bad x := by unfold bad; split <;> norm_num
  calc
    _ ≤ 𝔼 y : CubeSpace R m, ∑ v ∈ S, bad (form v y) := by
      refine Finset.expect_le_expect fun y _ => ?_
      by_cases h : ∀ v ∈ S, IsUnit (form v y)
      · have he : (∏ v ∈ S, (1 - bad (form v y))) = 1 :=
          Finset.prod_eq_one fun v hv => by simp [bad,h v hv]
        rw [he,sub_self]
        exact Finset.sum_nonneg fun _ _ => hn _
      push Not at h
      obtain ⟨v,hv,hv'⟩ := h
      have he : (∏ v ∈ S, (1 - bad (form v y))) = 0 :=
        Finset.prod_eq_zero hv (by simp [bad,hv'])
      rw [he,sub_zero]
      exact le_trans (show (1:ℝ) ≤ bad (form v y) by simp [bad,hv'])
        (Finset.single_le_sum (fun v _ => hn (form v y)) hv)
    _ = ∑ _ ∈ S, density R := by
      rw [Finset.expect_sum_comm]
      exact Finset.sum_congr rfl fun v _ => form_uniform v bad
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem a_cases {p : ℕ} (hp : p.Prime) :
    ((∀ y, survive K w S b p y = 0) ∧ a K w S b p = 1) ∨
      a K w S b p ≤ (↑(S.card*dK):ℝ)/p := by
  let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
  by_cases hl : p ≤ w
  · have hd : p ∣ classModulus w :=
      Finset.dvd_prod_of_mem (fun q : Small w => q.val)
        (Finset.mem_univ ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le hl),hp⟩⟩)
    have hz : (classModulus w : ModRing K p) = 0 := by
      obtain ⟨u,hu⟩ := hd
      rw [hu,Nat.cast_mul,cast_zero,zero_mul]
    have hc (y) : survive K w S b p y = survive K w S b p 0 := by
      simp only [survive_prime K w S b hp,hz,zero_smul,add_zero]
    have ha : a K w S b p = 1 - survive K w S b p 0 := by
      rw [a_prime K w S b hp]
      simp only [hc,Fintype.expect_const]
    rcases survive_cases K w S b p 0 with h|h
    · exact Or.inl ⟨fun y => (hc y).trans h,by rw [ha,h,sub_zero]⟩
    exact Or.inr (by rw [ha,h,sub_self]; positivity)
  right
  have hd : p.Coprime (classModulus w) := by
    unfold classModulus
    refine Nat.coprime_prod_right_iff.mpr fun q _ => ?_
    have hq : q.val < w + 1 := Finset.mem_range.mp (Finset.mem_filter.mp q.property).1
    exact (Nat.coprime_primes hp (small_prime q)).mpr (by omega)
  have hu : IsUnit (classModulus w : ModRing K p) := by
    have hc := hd.symm.isCoprime.map (Int.castRingHom (ModRing K p))
    simpa only [Int.coe_castRingHom,Int.cast_natCast,cast_zero,isCoprime_zero_right] using hc
  let f (y : CubeSpace (ModRing K p) m) := 1 - ∏ v ∈ S, (1 - bad (form v y))
  rw [a_prime K w S b hp]
  simp only [survive_prime K w S b hp]
  refine (affine_average hu (modCube K p b) f).trans_le ((failure_average S).trans ?_)
  rw [Nat.cast_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (density_le hp (cast_zero K p) (card_modRing K p))
    (Nat.cast_nonneg _)

theorem a_bound {p : ℕ} (hp : p.Prime) (h : a K w S b p ≠ 1) :
    a K w S b p ≤ (↑(S.card*dK):ℝ)/p :=
  (a_cases K w S b hp).resolve_left (fun hx => h hx.2)

end SarnakK.PrimeClasses.Kai
