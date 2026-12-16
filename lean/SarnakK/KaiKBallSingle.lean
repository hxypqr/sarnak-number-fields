module

public import SarnakK.MixedKKaiCorollary
public import SarnakK.KaiKEulerEstimate
public import SarnakK.KaiKBallSmooth

/-!
# One marked vertex of a zero-dimensional cube

This is the one-point specialization needed for a translated short
averaging box. Its local correction is exactly one at every prime.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators
open OrdinaryLaw Frequency Metric

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "M" => mixedEmbedding.mixedSpace K


namespace BallSieve

def singleton : Finset (Finset (Fin 0)) := {∅}

def base (x : 𝓞 K) : CubeSpace (𝓞 K) 0 := (x,0)

variable (K)

theorem failure_le (b : CubeSpace (𝓞 K) 0) {p : ℕ} (hp : p.Prime) :
    a K 0 singleton b p ≤ (dK:ℝ)/p := by
  let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
  rw [singleton,a_singleton K b ∅ hp]
  exact density_le hp (cast_zero K p) (card_modRing K p)

theorem single_factor (b : CubeSpace (𝓞 K) 0) (p : ℕ) :
    latticeFactor K 0 singleton b p = 1 := by
  by_cases hp : p.Prime
  · let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    have hu : 0 < Nat.card (ModRing K p)ˣ := Nat.card_pos
    have hden : 0 < 1 - density (ModRing K p) := by
      rw [density_via_units]
      positivity
    rw [latticeFactor_tail K 0 singleton b hp.pos,primeFactor,dite_eq_left hp]
    simp only [LocalFactor.beta,singleton,Finset.prod_singleton,← Finset.expect_div,
      Finset.expect_sub_distrib,Fintype.expect_const,form_uniform]
    exact div_self hden.ne'
  simp [latticeFactor,hp]

theorem single_product (b : CubeSpace (𝓞 K) 0) (Q : ℕ) :
    primeModel K Q 1 * (∏ p ∈ sievePrimes Q, (1-a K 0 singleton b p)) =
      (dedekindZeta_residue K)⁻¹ := by
  have he : (∏ p ∈ sievePrimes Q, (1-a K 0 singleton b p)) =
      ∏ p ∈ Finset.range (Q+1), (1-a K 0 singleton b p) := by
    refine Finset.prod_subset (Finset.filter_subset _ _) fun p h h' => ?_
    have hn : ¬ p.Prime := fun hp => h' (Finset.mem_filter.mpr ⟨h,hp⟩)
    simp [a,hn]
  rw [primeModel,mul_assoc,he,← Finset.prod_mul_distrib]
  conv_rhs => rw [← mul_one (dedekindZeta_residue K)⁻¹]
  refine congrArg _ (Finset.prod_eq_one fun p _ => ?_)
  have h := latticeFactor_survive K 0 singleton b p
  rw [single_factor,show singleton.card = 1 from Finset.card_singleton _,pow_one] at h
  exact h.symm

theorem single_value (x : 𝓞 K) (z : CubeSpace (𝓞 K) 0) (Q : ℕ) :
    primeModel K Q (x+z.1) =
      primeModel K Q 1 * ∏ p ∈ sievePrimes Q,
        survive K 0 singleton (base x) p (modCube K p z) := by
  have he : (∏ p ∈ sievePrimes Q, survive K 0 singleton (base x) p (modCube K p z)) =
      ∏ p ∈ Finset.range (Q+1), survive K 0 singleton (base x) p (modCube K p z) := by
    refine Finset.prod_subset (Finset.filter_subset _ _) fun p h h' => ?_
    have hn : ¬ p.Prime := fun hp => h' (Finset.mem_filter.mpr ⟨h,hp⟩)
    simp [survive,hn]
  rw [primeModel,primeModel,mul_assoc,he,← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun p _ => ?_)
  simpa [singleton,vertex,classModulus_zero,base] using
    primeModelFactor_survive K 0 singleton (base x) p z

def domain (B : Finset (𝓞 K)) := latticeDomain K B 0 (0 : CubeSpace (𝓞 K) 0)

theorem mem_domain (B : Finset (𝓞 K)) (z : CubeSpace (𝓞 K) 0) :
    z ∈ domain K B ↔ z.1 ∈ B := by
  rw [domain,mem_latticeDomain]
  simp only [classModulus_zero,Nat.cast_one,one_smul,zero_add]
  constructor
  · intro h
    simpa [vertex] using h ∅
  intro h v
  rw [Subsingleton.elim v ∅]
  simpa [vertex] using h

theorem sum_domain (B : Finset (𝓞 K)) (f : 𝓞 K → ℝ) :
    (∑ z ∈ domain K B, f z.1) = ∑ x ∈ B, f x := by
  refine Finset.sum_bij (fun z _ => z.1) (fun z hz => (mem_domain K B z).mp hz)
    (fun z _ t _ h => Prod.ext h (Subsingleton.elim _ _)) ?_ (fun _ _ => rfl)
  exact fun x hx => ⟨base x,(mem_domain K B _).mpr hx,rfl⟩

theorem domain_card (B : Finset (𝓞 K)) : (domain K B).card = B.card := by
  simpa using sum_domain K B (fun _ => 1)

theorem sum_model (B : Finset (𝓞 K)) (x : 𝓞 K) (Q : ℕ) :
    (∑ y ∈ B, primeModel K Q (x+y)) =
      primeModel K Q 1 * (∑ z ∈ domain K B, ∏ p ∈ sievePrimes Q,
        survive K 0 singleton (base x) p (modCube K p z)) := by
  rw [← sum_domain K B (fun y => primeModel K Q (x+y)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => single_value K x z Q

end BallSieve
end SarnakK.PrimeClasses.Kai
