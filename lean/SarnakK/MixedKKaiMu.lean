module

public import SarnakK.MixedKKaiIdeal

/-!
# Möbius inversion on nonzero integral ideals
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)


variable {C D I : Ideal (𝓞 K)} {X : ℕ}

def mu (C : IdlK) : ℝ :=
  if (normalizedFactors C).Nodup then (-1)^(normalizedFactors C).card else 0

theorem mu_le (C : IdlK) : |mu C| ≤ 1 := by
  unfold mu
  split <;> simp

theorem support_mono (hC : C ≠ 0) (hd : D ∣ C) : support D ⊆ support C := by
  intro I hI
  obtain ⟨hp,hi⟩ := (support_iff (ne_zero_of_dvd_ne_zero hC hd)).mp hI
  exact (support_iff hC).mpr ⟨hp,dvd_trans hi hd⟩

theorem support_empty (hC : C ≠ 0) : support C = ∅ ↔ C = 1 := by
  constructor
  · intro h
    have hz : normalizedFactors C = 0 := Multiset.toFinset_eq_empty.mp h
    have hc := Ideal.prod_normalizedFactors_eq_self hC
    rw [hz,Multiset.prod_zero] at hc
    exact hc.symm
  rintro rfl
  rw [support,normalizedFactors_one]
  rfl

def combine (S : Finset IdlK) := ∏ P ∈ S, P

theorem combine_support (hC : C ≠ 0) (hμ : mu C ≠ 0) : combine (support C) = C := by
  have hd : (normalizedFactors C).Nodup := by
    by_contra hn
    exact hμ (ite_eq_right hn)
  change (Multiset.map id (normalizedFactors C).toFinset.val).prod = C
  rw [Multiset.map_id,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hd]
  exact Ideal.prod_normalizedFactors_eq_self hC

theorem support_combine {S : Finset IdlK} (hs : ∀ P ∈ S, Prime P) :
    support (combine S) = S := by
  rw [support,combine,factorization hs]
  exact Finset.val_toFinset _

theorem mu_combine {S : Finset IdlK} (hs : ∀ P ∈ S, Prime P) :
    mu (combine S) = (-1)^S.card := by
  rw [mu,combine,factorization hs,ite_eq_left S.nodup]
  rfl

theorem mu_sum (hC : C ≠ 0) : ∑ I ∈ divisors C, mu I = if C = 1 then 1 else 0 := by
  let U := (support C).powerset
  have hp (S : Finset IdlK) (hS : S ∈ U) : ∀ P ∈ S, Prime P :=
    fun _ h => ((support_iff hC).mp (Finset.mem_powerset.mp hS h)).1
  have hi : Set.InjOn combine (U : Set (Finset IdlK)) := by
    intro S hS T hT he
    rw [← support_combine (hp S hS),← support_combine (hp T hT),he]
  have hs : U.image combine ⊆ divisors C := by
    intro I hI
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hI
    exact (mem_divisors hC).mpr (squarefree_dvd hC (Finset.mem_powerset.mp hS))
  have hz (I : IdlK) (hI : I ∈ divisors C) (hn : I ∉ U.image combine) : mu I = 0 := by
    by_contra hu
    have hd := (mem_divisors hC).mp hI
    exact hn (Finset.mem_image.mpr ⟨support I,
      Finset.mem_powerset.mpr (support_mono hC hd),
      combine_support (ne_zero_of_dvd_ne_zero hC hd) hu⟩)
  rw [← Finset.sum_subset hs hz,Finset.sum_image hi]
  have he : (∑ S ∈ U, (-1:ℝ)^S.card) = ∏ _ ∈ support C, ((-1:ℝ)+1) := by
    simpa only [U,Finset.prod_const] using
      (Finset.prod_add_one (f:=fun _ : IdlK => (-1:ℝ)) (support C)).symm
  refine (Finset.sum_congr rfl (fun S hS => mu_combine (hp S hS))).trans (he.trans ?_)
  rw [neg_add_cancel,Finset.prod_const]
  by_cases h : C = 1
  · rw [ite_eq_left h,(support_empty hC).mpr h,Finset.card_empty,pow_zero]
  rw [ite_eq_right h,zero_pow (by simpa [support_empty hC] using h)]

theorem mu_window (hC : C ∈ window K X) :
    (∑ D ∈ window K X, if D ∣ C then mu D else 0) = if C = 1 then 1 else 0 :=
  (divisor_sum hC mu).trans (mu_sum (mem_window.mp hC).1)

end SarnakK.PrimeClasses.Kai.Vaughan
