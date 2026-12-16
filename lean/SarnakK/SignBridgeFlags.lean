module

public import SarnakK.SignBridgeLineLift
public import SarnakK.RowSignComplex

/-!
# Expanding independent line differences into signed integer patterns
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

open Finset
abbrev Flag (k : ℕ) := Fin k × Fin k

def jump {k : ℕ} (t : Flag k) := ((t.1.val:ℤ) - t.2.val)

def coeff {s k : ℕ} (w : Fin s → Flag k) (ω : Finset (Fin s)) := ∑ i ∈ ω, jump (w i)

theorem coeff_empty {s k : ℕ} (w : Fin s → Flag k) : coeff w ∅ = 0 := sum_empty

theorem coeff_bound {s k : ℕ} (w : Fin s → Flag k) (ω : Finset (Fin s)) :
    (coeff w ω).natAbs ≤ s*k := by
  have hc : ω.card ≤ s := (card_le_univ ω).trans_eq (Fintype.card_fin _)
  have ha : |coeff w ω| ≤ ((s*k:ℕ):ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => (k:ℤ)) fun i _ => ?_).trans ?_
    · unfold jump
      have hi := (w i).1.isLt
      have hj := (w i).2.isLt
      rw [abs_le]
      omega
    · rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
      exact_mod_cast Nat.mul_le_mul_right k hc
  rw [abs_le] at ha
  omega

theorem vertex_multiply (n : ℕ) (x y : ℂ) :
    vertexConj (n+1) y * vertexConj n x = vertexConj n (x * conj y) := by
  rw [vertexConj_succ]
  by_cases h : Even n <;> simp [vertexConj,h,mul_comm]

private theorem lift_powerset {α β : Type} (j : α ↪ β) (s : Finset α) :
    (s.map j).powerset = s.powerset.map (mapEmbedding j).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ht
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hu))
  · simp only [card_powerset,card_map,le_refl]

variable {G : Type} [AddCommGroup G] {s k : ℕ}

def corners (w : Fin s → Flag k) (F : G → ℂ) (a x : G) :=
  ∏ ω : Finset (Fin s), vertexConj ω.card (F (x + coeff w ω • a))

theorem corners_succ (t : Flag k) (w : Fin s → Flag k) (F : G → ℂ) (a x : G) :
    corners (Fin.cons t w : Fin (s+1) → Flag k) F a x =
      corners w (vdiff F (jump t • a)) a x := by
  let j : Fin s ↪ Fin (s+1) := ⟨Fin.succ,Fin.succ_injective _⟩
  let v : Fin (s+1) → Flag k := Fin.cons t w
  have hu : (univ : Finset (Fin (s+1))) = insert 0 (univ.map j) := by
    rw [Fin.univ_succ,cons_eq_insert]
  have hz (ω : Finset (Fin s)) : (0 : Fin (s+1)) ∉ ω.map j := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_map.mp h
    exact Fin.succ_ne_zero i hi
  unfold corners
  rw [← powerset_univ,hu,prod_powerset_insert (hz _),lift_powerset,powerset_univ,
    prod_map,prod_map,mul_comm,← prod_mul_distrib]
  refine prod_congr rfl fun ω _ => ?_
  have he : coeff v (ω.map j) = coeff w ω := by
    rw [coeff,coeff,sum_map]
    exact sum_congr rfl fun i _ => congrArg jump (Fin.cons_succ (α := fun _ => Flag k) t w i)
  have ha : coeff v (insert 0 (ω.map j)) = coeff w ω + jump t := by
    change (∑ i ∈ insert 0 (ω.map j), jump (v i)) = _
    rw [sum_insert (hz _),show v 0 = t from Fin.cons_zero (α := fun _ => Flag k) _ _,
      add_comm,← he]
    rfl
  change vertexConj (insert 0 (ω.map j)).card (F (x + coeff v (insert 0 (ω.map j)) • a)) *
    vertexConj (ω.map j).card (F (x + coeff v (ω.map j) • a)) = _
  rw [ha,he,add_smul,← add_assoc,card_insert_of_notMem (hz _),card_map,vertex_multiply]
  rfl

end SarnakK.PrimeTransfer.MarkWave.Short
