module

public import SarnakK.KaiKSurviveBound

/-!
# The Cramér model and its predicted count on an affine cube class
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


theorem primeModelFactor_survive (p : ℕ) (z : CubeSpace (𝓞 K) m) :
    (∏ v ∈ S, primeModelFactor K
      (vertex (𝓞 K) v (b + (classModulus w : 𝓞 K) • z)) p) =
      primeModelFactor K 1 p ^ S.card * survive K w S b p (modCube K p z) := by
  by_cases hp : p.Prime
  · let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    have he : modCube K p (b + (classModulus w : 𝓞 K) • z) =
        modCube K p b + (classModulus w : ModRing K p) • modCube K p z := by
      ext <;> simp [modCube]
    rw [survive_prime K w S b hp,← Finset.prod_const,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hv : reduceMod K p (vertex (𝓞 K) v (b + (classModulus w : 𝓞 K) • z)) =
        form v (modCube K p b + (classModulus w : ModRing K p) • modCube K p z) := by
      rw [← he]
      exact vertex_reduce K p v _
    rw [primeModelFactor,dite_eq_left hp,primeModelFactor,dite_eq_left hp,hv,map_one]
    simp only [bad,isUnit_one,not_true_eq_false,ite_false,sub_zero]
    ring
  simp [primeModelFactor,survive,hp]

theorem weighted_primeModel (B : Finset (𝓞 K)) (w : ℕ) (S : Finset (Finset (Fin m)))
    (b : CubeSpace (𝓞 K) m) (Q : ℕ) :
    weighted B w S b (primeModel K Q) =
      (primeModel K Q 1)^S.card *
        (∑ z ∈ latticeDomain K B w b, ∏ p ∈ Finset.range (Q+1) with p.Prime,
          survive K w S b p (modCube K p z)) := by
  rw [weighted,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hp : (∏ p ∈ Finset.range (Q+1) with p.Prime, survive K w S b p (modCube K p z)) =
      ∏ p ∈ Finset.range (Q+1), survive K w S b p (modCube K p z) := by
    refine Finset.prod_subset (Finset.filter_subset _ _) fun p h h' => ?_
    have hn : ¬ p.Prime := fun hp => h' (Finset.mem_filter.mpr ⟨h,hp⟩)
    simp [survive,hn]
  simp only [primeModel,Finset.prod_mul_distrib,Finset.prod_const]
  rw [Finset.prod_comm]
  simp only [primeModelFactor_survive,Finset.prod_mul_distrib,Finset.prod_pow,
    mul_pow,hp,mul_assoc]

theorem latticeFactor_survive (p : ℕ) :
    latticeFactor K w S b p = primeModelFactor K 1 p ^ S.card * (1 - a K w S b p) := by
  by_cases hp : p.Prime
  · let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    rw [latticeFactor,dite_eq_left hp,primeModelFactor,dite_eq_left hp,a_prime K w S b hp]
    simp only [map_one,show bad (1 : ModRing K p) = 0 by simp [bad],sub_zero,
      classBeta,Finset.prod_div_distrib,Finset.prod_const,← Finset.expect_div,
      Finset.expect_sub_distrib,Fintype.expect_const,sub_sub_cancel,survive_prime K w S b hp,
      one_div,inv_pow,← div_eq_inv_mul]
    rfl
  simp [latticeFactor,primeModelFactor,a,hp]

theorem latticeFactor_cutoff {Q : ℕ} (h : w ≤ Q) :
    (∏' p, latticeFactor K w S b p) =
      (∏ p ∈ Finset.range (Q+1), latticeFactor K w S b p) * eulerTail K S Q := by
  have ht : (fun n : ℕ => latticeFactor K w S b (n + (Q + 1))) =
      fun n : ℕ => primeFactor K S (n + (Q + 1)) :=
    funext fun _ => latticeFactor_tail K w S b (by omega)
  have hm : Multipliable (fun n : ℕ => latticeFactor K w S b (n + (Q + 1))) := by
    rw [ht]
    exact multipliable_primeFactor_tail K S Q
  rw [← Multipliable.prod_mul_tprod_nat_mul' (f := latticeFactor K w S b) (k := Q+1) hm,ht]
  rfl

variable {K} in
theorem mainValue_primeModel (e : Coordinates K) (w : ℕ) (S : Finset (Finset (Fin m)))
    (b : CubeSpace (𝓞 K) m) (N : ℝ) {Q : ℕ} (h : w ≤ Q) :
    mainValue e w S b N = (primeModel K Q 1)^S.card *
      (volume.real (classBody e w b N) *
        (∏ p ∈ Finset.range (Q+1) with p.Prime, (1 - a K w S b p))) * eulerTail K S Q := by
  have hp : (∏ p ∈ Finset.range (Q+1) with p.Prime, (1 - a K w S b p)) =
      ∏ p ∈ Finset.range (Q+1), (1 - a K w S b p) := by
    refine Finset.prod_subset (Finset.filter_subset _ _) fun p h h' => ?_
    have hn : ¬ p.Prime := fun hp => h' (Finset.mem_filter.mpr ⟨h,hp⟩)
    simp [a,hn]
  rw [mainValue,latticeFactor_cutoff K w S b h,hp]
  simp only [latticeFactor_survive,Finset.prod_mul_distrib,Finset.prod_pow,primeModel,mul_pow]
  ring

end SarnakK.PrimeClasses.Kai
