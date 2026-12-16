module

public import SarnakK.RowSignKai
public import SarnakK.RowSignEmpty

/-!
# Uniform bounds on each residue count including the singleton
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "dK" => Module.finrank ℚ K

theorem bounded_lift (e : Coordinates K) {w : ℕ} (a : Residues K w m) :
    ∃ b : CubeSpace (𝓞 K) m, cubeResidues K w b = a ∧
      ‖realParameters e b‖ ≤ (classModulus w:ℝ) := by
  obtain ⟨x,rfl⟩ := simultaneous_lift K a
  let q := classModulus w
  let l := flatten e m
  let b := l.symm (fun i => l x i % (q:ℤ))
  let z := l.symm (fun i => l x i / (q:ℤ))
  have hq : (0:ℤ) < q := by unfold q; exact_mod_cast classModulus_pos w
  refine ⟨b,((same_cube K w x b).mpr ⟨z,?_⟩).symm,?_⟩
  · apply l.injective
    funext i
    apply Int.cast_injective (α := ℝ)
    change realParameters e x i = realParameters e (b + (q : 𝓞 K) • z) i
    rw [realParameters_affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change (l x i:ℝ) = (l b i:ℝ) + q * (l z i:ℝ)
    simp only [b,z,l.apply_symm_apply]
    exact_mod_cast (Int.emod_add_mul_ediv (l x i) (q:ℤ)).symm
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  change |(l b i:ℝ)| ≤ (q:ℝ)
  rw [show l b i = l x i % (q:ℤ) from congrFun (l.apply_symm_apply _) i]
  have he : |l x i % (q:ℤ)| ≤ (q:ℤ) := by
    rw [abs_of_nonneg (Int.emod_nonneg _ hq.ne')]
    exact (Int.emod_lt_of_pos _ hq).le
  exact_mod_cast he

private theorem square_error {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (h : |x^2-y^2| ≤ t^2) : |x-y| ≤ t := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith [mul_nonneg hy (sub_nonneg.mpr h)]

private theorem empty_factor (w m : ℕ) (b : CubeSpace (𝓞 K) m) :
    (∏' p, latticeFactor K w (∅ : Finset (Finset (Fin m))) b p) = 1 := by
  have h (p : ℕ) : latticeFactor K w (∅ : Finset (Finset (Fin m))) b p = 1 := by
    rw [latticeFactor]
    split
    · simp only [classBeta,Finset.prod_empty,Fintype.expect_const]
    · rfl
  simp [h]

theorem KaiScale.count {e : Coordinates K} {i w : ℕ} {b : CubeSpace (𝓞 K) m} {R : ℝ}
    (h : KaiScale e i w b R) (hm : 2 ≤ m) (hR : 2^i ≤ R)
    (h₀ : |((latticeDomain K (centredBox e R) w b).card:ℝ) - volume.real (classBody e w b R)| ≤
        (i:ℝ)⁻¹ * (classScale R : ℝ)^(dK*(m+1)))
    (S : Finset (Finset (Fin m))) :
    |latticeSum K (centredBox e R) w S b - volume.real (classBody e w b R) *
      ((dedekindZeta_residue K)⁻¹ ^ S.card * (∏' p, latticeFactor K w S b p))| ≤
        (i:ℝ)⁻¹ * (classScale R : ℝ)^(dK*(m+1)) := by
  have hd : 2 ≤ dK * (m+1) := by
    simpa only [one_mul] using Nat.mul_le_mul (show 1 ≤ dK from Module.finrank_pos)
      (show 2 ≤ m+1 by omega)
  have hR' : 0 < (⌊R⌋₊:ℝ) := lt_of_lt_of_le (by positivity) (dyadic_floor_le hR)
  have hN : 0 < (classScale R : ℝ) := by rw [classScale,Nat.cast_mul]; positivity
  by_cases hS : 2 ≤ S.card
  · have h' := h.1 S hS hd (fun _ _ _ _ huv => cube_index K (classModulus_pos w) huv)
    rwa [abs_div,abs_of_pos (pow_pos hN _),div_le_iff₀ (pow_pos hN _)] at h'
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simpa only [latticeSum,Finset.prod_empty,Finset.sum_const,nsmul_eq_mul,mul_one,
      empty_factor,Finset.card_empty,pow_zero] using h₀
  have hp := Finset.card_pos.mpr hs
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  have hn : 0 ≤ latticeSum K (centredBox e R) w {v} b :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mangoldt_nonneg K _
  have hz := (dedekindZeta_residue_pos K).le
  have ha : 0 ≤ ∏' p, latticeFactor K w {v} b p := tprod_nonneg (latticeFactor_nonneg K w {v} b)
  rw [Finset.card_singleton,pow_one]
  refine square_error hn (mul_nonneg measureReal_nonneg (mul_nonneg (inv_nonneg.mpr hz) ha))
    (by positivity) ?_
  have h' := h.2 v (by omega) (one_vertex_index K (classModulus_pos w) v)
  have he : pairSum K (centredBox e R) w v b = latticeSum K (centredBox e R) w {v} b ^ 2 := by
    simp only [pairSum,latticeSum,Finset.prod_singleton,sq,Finset.sum_product,Finset.sum_mul_sum]
  rw [abs_div,abs_of_pos (pow_pos hN _),div_le_iff₀ (pow_pos hN _),he,pairFactor_product,
    pow_mul] at h'
  rw [mul_pow,mul_pow,mul_pow]
  exact h'

end SarnakK.PrimeClasses
