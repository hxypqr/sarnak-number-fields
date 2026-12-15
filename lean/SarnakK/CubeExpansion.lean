module

public import SarnakK.VonNeumann

/-!
# The finite-group Gowers power as a sum over vertices

For real-valued functions conjugation drops out. Splitting the faces according
to the first coordinate turns the vertex product into the product of first
differences, with a single new averaging variable at each step.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Finset

private lemma powerset_of_map {α β : Type} (j : α ↪ β) (s : Finset α) :
    (s.map j).powerset = s.powerset.map (mapEmbedding j).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_map.mp ht
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hu))
  · simp only [card_powerset, card_map, le_refl]

variable {H : Type} [AddCommGroup H]

private lemma vertex_prod_succ (n : ℕ) (f : H → ℝ) (x h : H) (v : Fin n → H) :
    (∏ ω : Finset (Fin (n+1)), f (x + ∑ i ∈ ω, (Fin.cons h v : Fin (n+1) → H) i)) =
      ∏ ω : Finset (Fin n), f (x + (∑ i ∈ ω, v i) + h) * f (x + ∑ i ∈ ω, v i) := by
  let j : Fin n ↪ Fin (n+1) := ⟨Fin.succ, Fin.succ_injective _⟩
  let w : Fin (n+1) → H := Fin.cons h v
  have hu : (univ : Finset (Fin (n+1))) = insert 0 (univ.map j) := by
    rw [Fin.univ_succ, cons_eq_insert]
  have hzero (t : Finset (Fin n)) : (0 : Fin (n+1)) ∉ t.map j := by
    intro ht
    obtain ⟨i, _, hi⟩ := mem_map.mp ht
    exact Fin.succ_ne_zero i hi
  rw [← powerset_univ, hu, prod_powerset_insert (hzero _), powerset_of_map, powerset_univ,
    prod_map, prod_map, mul_comm, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  change f (x + ∑ i ∈ insert 0 (t.map j), w i) * f (x + ∑ i ∈ t.map j, w i) = _
  have hw : (∑ i ∈ t.map j, w i) = ∑ i ∈ t, v i := by
    rw [sum_map]
    refine sum_congr rfl fun i _ => ?_
    exact Fin.cons_succ (α := fun _ : Fin (n+1) => H) h v i
  have hw0 : w 0 = h := Fin.cons_zero (α := fun _ : Fin (n+1) => H) h v
  rw [sum_insert (hzero t), hw, hw0, add_comm h, ← add_assoc]

variable [Fintype H]

private def vertexSum (n : ℕ) (f : H → ℝ) : ℝ :=
  ∑ p : H × (Fin n → H), ∏ ω : Finset (Fin n), f (p.1 + ∑ i ∈ ω, p.2 i)

private lemma vertexSum_succ (n : ℕ) (f : H → ℝ) :
    vertexSum (n+1) f = ∑ h : H, vertexSum n (fun x => f (x+h) * f x) := by
  simp only [vertexSum, Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  symm
  calc
    _ = ∑ p : H × (Fin n → H), ∏ ω : Finset (Fin n),
        f (x + (∑ i ∈ ω, p.2 i) + p.1) * f (x + ∑ i ∈ ω, p.2 i) := by
      rw [Fintype.sum_prod_type]
    _ = _ := by
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => H)) _ _ ?_
      exact fun p => (vertex_prod_succ n f x p.1 p.2).symm

private lemma vertexSum_zero (f : H → ℝ) : vertexSum 0 f = ∑ x : H, f x := by
  have hz : (univ : Finset (Fin 0)) = ∅ := by ext i; exact Fin.elim0 i
  have hu : (univ : Finset (Finset (Fin 0))) = {∅} := by
    rw [← powerset_univ, hz, powerset_empty]
  simp only [vertexSum, Fintype.sum_prod_type, hu, prod_singleton, sum_empty, add_zero,
    Fintype.sum_unique]

private lemma vertexSum_one (f : H → ℝ) : vertexSum 1 f = (∑ x : H, f x) ^ 2 := by
  rw [vertexSum_succ]
  simp only [vertexSum_zero]
  rw [sum_comm, sq, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul]
  exact congrArg (· * f x) (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl))

/-- Expansion over a base point and all independent increments, with the
uniform probability normalization on the finite group. -/
theorem gowersPower_real (n : ℕ) (f : H → ℝ) :
    gowersPower n (fun t => (f t : ℂ)) =
      (∑ p : H × (Fin (n+1) → H), ∏ ω : Finset (Fin (n+1)),
        f (p.1 + ∑ i ∈ ω, p.2 i)) / (Fintype.card H : ℝ) ^ (n+2) := by
  change _ = vertexSum (n+1) f / (Fintype.card H : ℝ) ^ (n+2)
  induction n generalizing f with
  | zero =>
    rw [gowersPower, vertexSum_one, Fintype.expect_eq_sum_div_card,
      ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
  | succ n ih =>
    have hd (h : H) : multiplicativeDiff (fun t => (f t : ℂ)) h =
        (fun x => ((f (x+h) * f x : ℝ) : ℂ)) := by
      funext x
      simp [multiplicativeDiff]
    rw [gowersPower, vertexSum_succ, Fintype.expect_eq_sum_div_card]
    simp only [hd, ih]
    rw [← sum_div, div_div, ← pow_succ]

end SarnakK
