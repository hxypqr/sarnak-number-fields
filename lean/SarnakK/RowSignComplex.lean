module

public import SarnakK.BoxEmbedding
public import SarnakK.RowSignCube

/-!
# Complex cube sums with conjugation on odd vertices
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

open Finset

def vertexConj (n : ℕ) (z : ℂ) : ℂ := if Even n then z else conj z

theorem vertexConj_zero (n : ℕ) : vertexConj n 0 = 0 := by
  simp [vertexConj]

theorem vertexConj_succ (n : ℕ) (z : ℂ) :
    vertexConj (n+1) z = conj (vertexConj n z) := by
  by_cases h : Even n <;> simp [vertexConj,Nat.even_add_one,h]

theorem vertexConj_diff (n : ℕ) (x y : ℂ) :
    vertexConj (n+1) x * vertexConj n y = conj (vertexConj n (x * conj y)) := by
  rw [vertexConj_succ]
  by_cases h : Even n <;> simp [vertexConj,h]

private lemma conj_powerset_map {α β : Type} (j : α ↪ β) (s : Finset α) :
    (s.map j).powerset = s.powerset.map (mapEmbedding j).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_map.mp ht
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hu))
  · simp only [card_powerset, card_map, le_refl]

variable {H : Type} [AddCommGroup H]

/-- This unnormalized form keeps the scale independent of the number of
valid lattice points on a single residue class. -/
def complexCubeSum (B : Finset H) (s : ℕ) (f : H → ℂ) : ℝ :=
  (∑ p ∈ cubesIn B s, ∏ ω : Finset (Fin s),
    vertexConj ω.card (f (cubeVertex B s p ω))).re

def complexBoxUniformity (B : Finset H) (s : ℕ) (f : H → ℂ) : ℝ :=
  (complexCubeSum B s f / ((cubesIn B s).card : ℝ)) ^ (((2 : ℝ)^s)⁻¹)

private lemma conjugated_vertex_succ (n : ℕ) (f : H → ℂ) (x h : H) (v : Fin n → H) :
    (∏ ω : Finset (Fin (n+1)), vertexConj ω.card
      (f (x + ∑ i ∈ ω, (Fin.cons h v : Fin (n+1) → H) i))) =
      conj (∏ ω : Finset (Fin n), vertexConj ω.card
        (multiplicativeDiff f h (x + ∑ i ∈ ω, v i))) := by
  let j : Fin n ↪ Fin (n+1) := ⟨Fin.succ, Fin.succ_injective _⟩
  let w : Fin (n+1) → H := Fin.cons h v
  have hu : (univ : Finset (Fin (n+1))) = insert 0 (univ.map j) := by
    rw [Fin.univ_succ, cons_eq_insert]
  have hzero (t : Finset (Fin n)) : (0 : Fin (n+1)) ∉ t.map j := by
    intro ht
    obtain ⟨i, _, hi⟩ := mem_map.mp ht
    exact Fin.succ_ne_zero i hi
  rw [← powerset_univ, hu, prod_powerset_insert (hzero _), conj_powerset_map, powerset_univ,
    prod_map, prod_map, mul_comm, ← prod_mul_distrib,map_prod]
  refine prod_congr rfl fun t _ => ?_
  change vertexConj (insert 0 (t.map j)).card (f (x + ∑ i ∈ insert 0 (t.map j), w i)) *
    vertexConj (t.map j).card (f (x + ∑ i ∈ t.map j, w i)) = _
  have hw : (∑ i ∈ t.map j, w i) = ∑ i ∈ t, v i := by
    rw [sum_map]
    refine sum_congr rfl fun i _ => ?_
    exact Fin.cons_succ (α := fun _ : Fin (n+1) => H) h v i
  have hw0 : w 0 = h := Fin.cons_zero (α := fun _ : Fin (n+1) => H) h v
  rw [sum_insert (hzero t), hw, hw0, add_comm h, ← add_assoc,
    card_insert_of_notMem (hzero t), card_map,vertexConj_diff]
  rfl

variable [Fintype H]

def complexVertexSum (n : ℕ) (f : H → ℂ) : ℝ :=
  (∑ p : H × (Fin n → H), ∏ ω : Finset (Fin n),
    vertexConj ω.card (f (p.1 + ∑ i ∈ ω, p.2 i))).re

theorem complexVertexSum_succ (n : ℕ) (f : H → ℂ) :
    complexVertexSum (n+1) f = ∑ h : H, complexVertexSum n (multiplicativeDiff f h) := by
  simp only [complexVertexSum,Fintype.sum_prod_type,Complex.re_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  symm
  calc
    _ = ∑ p : H × (Fin n → H), (∏ ω : Finset (Fin n), vertexConj ω.card
        (multiplicativeDiff f p.1 (x + ∑ i ∈ ω, p.2 i))).re := by
      rw [Fintype.sum_prod_type]
    _ = _ := by
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => H)) _ _ ?_
      intro p
      exact (congrArg Complex.re (conjugated_vertex_succ n f x p.1 p.2)).symm

theorem complexVertexSum_zero (f : H → ℂ) :
    complexVertexSum 0 f = (∑ x : H, f x).re := by
  have hz : (univ : Finset (Fin 0)) = ∅ := by ext i; exact Fin.elim0 i
  have hu : (univ : Finset (Finset (Fin 0))) = {∅} := by
    rw [← powerset_univ, hz, powerset_empty]
  simp only [complexVertexSum, Fintype.sum_prod_type, hu, prod_singleton, sum_empty, add_zero,
    Fintype.sum_unique,card_empty,vertexConj,ite_eq_left (show Even (0:ℕ) from ⟨0,rfl⟩)]

theorem subgroupCube_complex_sum (n : ℕ) (f : H → ℂ) :
    subgroupCube (List.replicate n ⊤) f =
      complexVertexSum n f / (Fintype.card H : ℝ) ^ (n+1) := by
  induction n generalizing f with
  | zero =>
    rw [List.replicate_zero,subgroupCube,complexVertexSum_zero,
      Complex.re_expect,Complex.re_sum,Fintype.expect_eq_sum_div_card,pow_one]
  | succ n ih =>
    rw [List.replicate_succ,subgroupCube_top,complexVertexSum_succ,
      Fintype.expect_eq_sum_div_card]
    simp only [ih]
    rw [← sum_div,div_div,← pow_succ]

theorem gowersPower_complex (n : ℕ) (f : H → ℂ) :
    gowersPower n f = complexVertexSum (n+1) f / (Fintype.card H : ℝ) ^ (n+2) := by
  rw [← subgroupCube_full,subgroupCube_complex_sum]

end SarnakK
