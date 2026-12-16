module

public import SarnakK.KaiKWeights
public import SarnakK.IdealDivisorLog

/-!
# Finite ideal windows and divisor sums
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

def window (K : Type) [Field K] [NumberField K] (X : ℕ) : Finset (Ideal (𝓞 K)) :=
  ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) X).toFinset).erase 0

theorem mem_window : C ∈ window K X ↔ C ≠ 0 ∧ Ideal.absNorm C ≤ X := by
  simp only [window,Finset.mem_erase,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]

theorem norm_pos (hC : C ≠ 0) : 0 < Ideal.absNorm C :=
  Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hC)

theorem norm_le (hC : C ≠ 0) (hd : D ∣ C) : Ideal.absNorm D ≤ Ideal.absNorm C :=
  Nat.le_of_dvd (norm_pos hC) (map_dvd Ideal.absNorm hd)

theorem window_dvd (hC : C ∈ window K X) (hd : D ∣ C) : D ∈ window K X := by
  obtain ⟨h₁,h₂⟩ := mem_window.mp hC
  exact mem_window.mpr ⟨ne_zero_of_dvd_ne_zero h₁ hd,(norm_le h₁ hd).trans h₂⟩

def divisors (C : IdlK) := (window K (Ideal.absNorm C)).filter (· ∣ C)

theorem mem_divisors (hC : C ≠ 0) : D ∈ divisors C ↔ D ∣ C := by
  rw [divisors,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨window_dvd (mem_window.mpr ⟨hC,le_rfl⟩) h,h⟩⟩

theorem divisor_sum (hC : C ∈ window K X) (f : IdlK → ℝ) :
    (∑ D ∈ window K X, if D ∣ C then f D else 0) = ∑ D ∈ divisors C, f D := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext D
  rw [Finset.mem_filter,mem_divisors (mem_window.mp hC).1]
  exact ⟨And.right,fun h => ⟨window_dvd hC h,h⟩⟩

omit [NumberField K] in
theorem factor_ne_zero {S : Finset IdlK} (hs : ∀ P ∈ S, Prime P) :
    ∏ P ∈ S, P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P hP => (hs P hP).ne_zero

theorem factorization {S : Finset IdlK} (hs : ∀ P ∈ S, Prime P) :
    normalizedFactors (∏ P ∈ S, P) = S.val := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty,normalizedFactors_one]; rfl
  | @insert P S h ih =>
    have hp := hs P (Finset.mem_insert_self _ _)
    have ht : ∀ I ∈ S, Prime I := fun I hI => hs _ (Finset.mem_insert_of_mem hI)
    rw [Finset.prod_insert h,normalizedFactors_mul hp.ne_zero (factor_ne_zero ht),
      normalizedFactors_irreducible hp.irreducible,normalize_eq,ih ht,Finset.insert_val_of_notMem h,
      Multiset.singleton_add]

def support (C : IdlK) := (normalizedFactors C).toFinset

theorem support_iff (hC : C ≠ 0) : I ∈ support C ↔ Prime I ∧ I ∣ C := by
  rw [support,Multiset.mem_toFinset,mem_normalizedFactors_iff hC]

theorem squarefree_dvd (hC : C ≠ 0) {S : Finset IdlK} (hs : S ⊆ support C) :
    (∏ P ∈ S, P) ∣ C := by
  have hs' : S.val ≤ normalizedFactors C := Finset.val_le_iff_val_subset.mpr
    (fun _ h => Multiset.mem_toFinset.mp (hs h))
  have hd := Multiset.prod_dvd_prod_of_le hs'
  rw [Ideal.prod_normalizedFactors_eq_self hC] at hd
  change (Multiset.map id S.val).prod ∣ C
  rw [Multiset.map_id]
  exact hd

end SarnakK.PrimeClasses.Kai.Vaughan
