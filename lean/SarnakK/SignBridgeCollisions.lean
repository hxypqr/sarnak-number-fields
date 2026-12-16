module

public import SarnakK.SignBridgeFlags

/-!
# Few line patterns have coincident coefficients
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

open Finset
variable {s k : ℕ}

def collisions (k : ℕ) (u v : Finset (Fin s)) : Finset (Fin s → Flag k) :=
  univ.filter fun w => coeff w u = coeff w v

theorem collision_card {u v : Finset (Fin s)} {i : Fin s} (hi : i ∈ u) (hn : i ∉ v) :
    (collisions k u v).card * k ≤ Fintype.card (Fin s → Flag k) := by
  let X := ↥(collisions k u v) × Fin k
  let pack (p : X) (j : Fin s) : Flag k :=
    (if i = j then p.2 else (p.1.val j).1, (p.1.val j).2)
  have hp : Function.Injective pack := by
    intro a b he
    have hh (j) (hj : i ≠ j) : a.1.val j = b.1.val j := by
      simpa only [pack,ite_eq_right hj,Prod.mk.eta] using congrFun he j
    have hh' (z : X) : jump (z.1.val i) + coeff z.1.val (u.erase i) = coeff z.1.val v := by
      have hz : coeff z.1.val u = coeff z.1.val v := (mem_filter.mp z.1.property).2
      rw [coeff,← add_sum_erase _ _ hi] at hz
      exact hz
    have hu : coeff a.1.val (u.erase i) = coeff b.1.val (u.erase i) :=
      sum_congr rfl fun j hj => congrArg jump (hh j (mem_erase.mp hj).1.symm)
    have hv : coeff a.1.val v = coeff b.1.val v :=
      sum_congr rfl fun j hj => congrArg jump (hh j (fun h => hn (h ▸ hj)))
    have ht := hh' a
    rw [hu,hv,← hh' b] at ht
    have hx := add_right_cancel ht
    have hy := congrFun he i
    simp only [pack,Prod.mk.injEq] at hy
    rw [jump,jump,hy.2,sub_left_inj,Int.ofNat_inj] at hx
    refine Prod.ext (Subtype.ext (funext fun j => ?_)) hy.1
    by_cases h : i = j
    · subst j; exact Prod.ext (Fin.ext hx) hy.2
    exact hh _ h
  simpa only [X,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
    Fintype.card_le_of_injective pack hp

def degenerate (k s : ℕ) : Finset (Fin s → Flag k) :=
  univ.filter fun w => ¬ Function.Injective (coeff w)

theorem degenerate_card (k s : ℕ) :
    (degenerate k s).card * k ≤ ((2^s)^2) * Fintype.card (Fin s → Flag k) := by
  let T := (univ : Finset (Finset (Fin s) × Finset (Fin s))).filter
    fun p => ∃ i ∈ p.1, i ∉ p.2
  have hc : T.card ≤ (2^s)^2 := by
    simpa only [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,sq] using card_le_univ T
  have hb : degenerate k s ⊆ T.biUnion (fun p => collisions k p.1 p.2) := by
    intro w hw
    have hn : ¬ Function.Injective (coeff w) := (mem_filter.mp hw).2
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨u,v,he,huv⟩ := hn
    by_cases hs : u ⊆ v
    · obtain ⟨i,hi,h⟩ := not_subset.mp (show ¬ v ⊆ u from fun h => huv (Subset.antisymm hs h))
      exact mem_biUnion.mpr ⟨(v,u),mem_filter.mpr ⟨mem_univ _,i,hi,h⟩,
        mem_filter.mpr ⟨mem_univ _,he.symm⟩⟩
    · obtain ⟨i,hi,h⟩ := not_subset.mp hs
      exact mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,i,hi,h⟩,
        mem_filter.mpr ⟨mem_univ _,he⟩⟩
  refine (Nat.mul_le_mul_right k ((card_le_card hb).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨i,hi,hj⟩ := (mem_filter.mp hp).2
  exact collision_card hi hj

end SarnakK.PrimeTransfer.MarkWave.Short
