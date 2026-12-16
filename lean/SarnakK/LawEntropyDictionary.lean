module

public import SarnakK.LawEntropyStep

/-!
# Passing from the selected rows to a measurable dictionary

For each public record two different rows meet in at most one site. This
gives a bound on the off-diagonal term using just a pointwise bound for
the mass of one row. The decoder stores the record and the selected tuple.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open MeasureTheory
open scoped Classical

variable {Ω B V D : Type} [MeasurableSpace Ω] [Fintype B] [Fintype V] [Fintype D]
    {L : D → Type} [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)]

theorem reveal_cost [Nonempty B] (G : Finset D)
    (c : D → ℝ) (hc : ∀ d, Real.log (Fintype.card (L d)) ≤ c d)
    {θ : ℝ} (hg : (∑ d ∈ G, c d) ≤ θ * ∑ d, c d) :
    Real.log (Fintype.card (B × (∀ i : ↥G, L i.val))) ≤
      Real.log (Fintype.card B) + θ * ∑ d, c d := by
  have hb : (Fintype.card B : ℝ) ≠ 0 := by positivity
  have hi (i : ↥G) : (Fintype.card (L i.val) : ℝ) ≠ 0 := by positivity
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul hb (by positivity),
    Fintype.card_pi,Nat.cast_prod,Real.log_prod (fun i _ => hi i)]
  refine add_le_add le_rfl (le_trans ?_ hg)
  rw [← Finset.sum_coe_sort G c]
  exact Finset.sum_le_sum fun i _ => hc i.val

omit [Fintype B] in
theorem overlap_envelope (π : B → V → D → ℝ)
    (hπ : ∀ b v d, 0 ≤ π b v d) {β : ℝ} (hb : 0 ≤ β)
    (hcap : ∀ b v d, rowFraction π b v d ≤ β)
    (U : D → ℝ) (hu : ∀ d, 0 ≤ U d)
    (hmax : ∀ b v d, π b v d ≤ U d)
    (hone : ∀ b d j, d ≠ j → Set.Subsingleton {v | π b v d ≠ 0 ∧ π b v j ≠ 0})
    (b : B) (d j : D) (hne : d ≠ j) :
    (∑ v, π b v d * rowFraction π b v j) ≤ U d * β := by
  have hz (v : V) (hv : ¬ (π b v d ≠ 0 ∧ π b v j ≠ 0)) :
      π b v d * rowFraction π b v j = 0 := by
    by_cases h : π b v d = 0
    · rw [h,zero_mul]
    have hj : π b v j = 0 := Classical.byContradiction fun hh => hv ⟨h,hh⟩
    rw [rowFraction,hj,zero_div,mul_zero]
  by_cases he : ∃ v, π b v d ≠ 0 ∧ π b v j ≠ 0
  · obtain ⟨v,hv⟩ := he
    rw [Finset.sum_eq_single v]
    · exact (mul_le_mul_of_nonneg_left (hcap b v j) (hπ b v d)).trans
        (mul_le_mul_of_nonneg_right (hmax b v d) hb)
    · exact fun x _ hx => hz x (fun hh => hx (hone b d j hne hh hv))
    · exact fun h => (h (Finset.mem_univ v)).elim
  rw [Finset.sum_eq_zero (fun v _ => hz v (fun h => he ⟨v,h⟩))]
  exact mul_nonneg (hu d) hb

omit [Fintype B] [Fintype V] in
theorem uniform_fraction (π : B → V → D → ℝ)
    (hπ : ∀ b v d, 0 ≤ π b v d)
    (N : ℕ) (hN : 0 < N)
    (hs : ∀ b v d, π b v d ≠ 0 → ∃ E : Finset D, N ≤ E.card ∧
      ∀ j ∈ E, π b v d ≤ π b v j) (b : B) (v : V) (d : D) :
    rowFraction π b v d ≤ (N : ℝ)⁻¹ := by
  by_cases hz : π b v d = 0
  · rw [rowFraction,hz,zero_div]
    positivity
  obtain ⟨E,hc,he⟩ := hs b v d hz
  have hi : (N : ℝ) * π b v d ≤ siteMass π b v := by
    calc
      _ ≤ (E.card : ℝ) * π b v d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hπ b v d)
      _ = ∑ _j ∈ E, π b v d := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ E, π b v j := Finset.sum_le_sum he
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
        (fun j _ _ => hπ b v j)
  have hp : 0 < π b v d := lt_of_le_of_ne (hπ b v d) (Ne.symm hz)
  have hm := lt_of_lt_of_le (mul_pos (by exact_mod_cast hN : (0:ℝ) < N) hp) hi
  rw [rowFraction,div_le_iff₀ hm,le_inv_mul_iff₀ (by positivity : (0:ℝ) < N)]
  exact hi

omit [Fintype B] [Fintype V] [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)] in
theorem joint_of_messages (u : Ω → B) (a : Ω → ∀ d, L d)
    (hu : ∀ b, MeasurableSet {s | u s = b})
    (ha : ∀ d z, MeasurableSet {s | a s d = z})
    (b : B) (x : ∀ d, L d) : MeasurableSet (jointCell u a b x) := by
  have he : jointCell u a b x = {s | u s = b} ∩ ⋂ d, {s | a s d = x d} := by
    ext s
    simp only [jointCell,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,funext_iff]
  rw [he]
  exact (hu b).inter (MeasurableSet.iInter fun d => ha d (x d))

theorem joint_table_measurable {X Z : Type} [Fintype X] [MeasurableSpace Z]
    (u : Ω → B) (a : Ω → X) (hm : ∀ b x, MeasurableSet (jointCell u a b x))
    (f : B → X → Z) : Measurable (fun s => f (u s) (a s)) := by
  intro E _
  have he : (fun s => f (u s) (a s)) ⁻¹' E =
      ⋃ i : B × X, if f i.1 i.2 ∈ E then jointCell u a i.1 i.2 else ∅ := by
    ext s
    constructor
    · intro hs
      change f (u s) (a s) ∈ E at hs
      exact Set.mem_iUnion.mpr ⟨(u s,a s),by rw [ite_eq_left hs]; exact ⟨rfl,rfl⟩⟩
    intro hs
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hs
    split at hi
    · rename_i h
      change f (u s) (a s) ∈ E
      rw [hi.1,hi.2]
      exact h
    · exact False.elim hi
  rw [he]
  refine MeasurableSet.iUnion fun i => ?_
  split
  · exact hm _ _
  exact MeasurableSet.empty

theorem table_dictionary [Nonempty B]
    (u : Ω → B) (a : Ω → ∀ d, L d) (hm : ∀ b x, MeasurableSet (jointCell u a b x))
    (G : Finset D) (c : D → ℝ) (hc : ∀ d, Real.log (Fintype.card (L d)) ≤ c d)
    {θ : ℝ} (hg : (∑ d ∈ G, c d) ≤ θ * ∑ d, c d)
    (C : B → V → (∀ i : ↥G, L i.val) → ℝ) (hC : ∀ b v x, |C b v x| ≤ 1) :
    ∃ W : Finset (V → ℝ), W.Nonempty ∧
      Real.log (2 * (W.card : ℝ)) ≤ Real.log (2 * (Fintype.card B : ℝ)) + θ * ∑ d, c d ∧
      (∀ w ∈ W, ∀ v, |w v| ≤ 1) ∧
      Measurable (fun s v => C (u s) v (fun i => a s i.val)) ∧
      ∀ s, (fun v => C (u s) v (fun i => a s i.val)) ∈ W := by
  let I := B × (∀ i : ↥G, L i.val)
  let w (z : I) (v : V) := C z.1 v z.2
  let W := Finset.univ.image w
  have hn : W.Nonempty := Finset.univ_nonempty.image w
  refine ⟨W,hn,?_,?_,?_,?_⟩
  · have hw : (W.card : ℝ) ≤ Fintype.card I := by
      exact_mod_cast (Finset.card_image_le.trans_eq Finset.card_univ : W.card ≤ Fintype.card I)
    have hp := Finset.card_pos.mpr hn
    refine (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hw
      (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),
      add_assoc]
    exact add_le_add le_rfl (reveal_cost (B := B) G c hc hg)
  · intro z hz v
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact hC _ _ _
  · exact joint_table_measurable u a hm (fun b x v => C b v (fun i => x i.val))
  intro s
  exact Finset.mem_image.mpr ⟨(u s,fun i => a s i.val),Finset.mem_univ _,rfl⟩

end SarnakK.Information
