module

public import SarnakK.HeckeBridgeCuts

/-!
# Lattice traces of arbitrary real half-spaces

A trace is determined by its cardinality and its vector sum. Indeed it
is the unique maximizer of the linear form among sets of that size:
every point outside is strictly below every point inside. The argument
also works if a bounding hyperplane contains many lattice points.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField
open scoped Classical

variable {K : Type} [Field K] {I : Type} [Fintype I]

def cutTrace (u : I → 𝓞 K) (q : LinearCut K) : Finset I :=
  Finset.univ.filter (fun i => cutAt q (u i))

theorem mem_cutTrace (u : I → 𝓞 K) (q : LinearCut K) (i : I) :
    i ∈ cutTrace u q ↔ cutAt q (u i) := by simp [cutTrace]

theorem cutTrace_rigid (u : I → 𝓞 K) (q : LinearCut K) (s : Finset I)
    (hc : (cutTrace u q).card = s.card)
    (hs : ∑ i ∈ cutTrace u q, u i = ∑ i ∈ s, u i) : cutTrace u q = s := by
  suffices hsub : s ⊆ cutTrace u q from (Finset.eq_of_subset_of_card_le hsub hc.le).symm
  intro i hi
  by_contra he
  let f (j : I) := q.1 (u j) - q.2
  have hf (j : I) : j ∈ cutTrace u q ↔ 0 ≤ f j := by
    rw [mem_cutTrace,cutAt,← sub_nonneg]
  have hlt : (∑ j, if j ∈ s then f j else 0) <
      ∑ j, if j ∈ cutTrace u q then f j else 0 := by
    refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,?_⟩
    · intro j _
      split_ifs with h h' h'
      · exact le_rfl
      · exact (lt_of_not_ge (mt (hf j).mpr h')).le
      · exact (hf j).mp h'
      exact le_rfl
    rw [ite_eq_left hi,ite_eq_right he]
    exact lt_of_not_ge (mt (hf i).mpr he)
  rw [Finset.sum_ite_mem,Finset.sum_ite_mem,Finset.univ_inter,Finset.univ_inter] at hlt
  unfold f at hlt
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← map_sum,← map_sum,
    Finset.sum_const,Finset.sum_const,hc,hs] at hlt
  exact lt_irrefl _ hlt

variable [NumberField K]
local notation "dK" => Module.finrank ℚ K

def cutTraces (e : Coordinates K) (h : ℕ) :=
  Set.range (cutTrace (fun v : ↥(cube e h) => v.val))

theorem cube_sum_mem (e : Coordinates K) (h : ℕ) (s : Finset ↥(cube e h)) :
    ∑ v ∈ s, v.val ∈ cube e (h^dK*h+1) := by
  apply (mem_cube_coords e _ _).mpr
  intro i
  have hc : s.card ≤ h^dK := by
    simpa only [Fintype.card_coe,card_cube] using Finset.card_le_univ s
  rw [map_sum,Finset.sum_apply]
  refine ⟨Finset.sum_nonneg (fun v _ => ((mem_cube_coords e h _).mp v.property i).1),?_⟩
  have hs : (∑ v ∈ s, e v.val i) ≤ ∑ _v ∈ s, (h : ℤ) :=
    Finset.sum_le_sum fun v _ => ((mem_cube_coords e h _).mp v.property i).2.le
  rw [Finset.sum_const,nsmul_eq_mul,← Nat.cast_mul] at hs
  exact hs.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (Nat.mul_le_mul_right h hc))

theorem cutTraces_card (e : Coordinates K) (h : ℕ) :
    Fintype.card ↥(cutTraces e h) ≤ (h^dK+1)*(h^dK*h+1)^dK := by
  let u (v : ↥(cube e h)) := v.val
  let C := cube e (h^dK*h+1)
  let f (s : ↥(cutTraces e h)) : Fin (h^dK+1) × ↥C :=
    (⟨s.val.card,Nat.lt_succ_of_le (by
      simpa only [Fintype.card_coe,card_cube] using Finset.card_le_univ s.val)⟩,
      ⟨∑ i ∈ s.val, u i,cube_sum_mem e h s.val⟩)
  have hi : Function.Injective f := by
    intro s t he
    have hc : s.val.card = t.val.card := congrArg (fun z => z.1.val) he
    have hs : ∑ i ∈ s.val, u i = ∑ i ∈ t.val, u i := congrArg (fun z => z.2.val) he
    apply Subtype.ext
    obtain ⟨q,hq⟩ := s.property
    exact hq.symm.trans (cutTrace_rigid u q t.val (hq ▸ hc) (hq ▸ hs))
  exact (Fintype.card_le_of_injective f hi).trans_eq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,card_cube])

def maskDegree (d : ℕ) := (d+1) + (d+2)*d

theorem cutTraces_polynomial (e : Coordinates K) {h : ℕ} (hh : 2 ≤ h) :
    Fintype.card ↥(cutTraces e h) ≤ h ^ maskDegree dK := by
  have h₁ : 1 ≤ h := by omega
  have h₂ (m : ℕ) : h^m+1 ≤ h^(m+1) := by
    rw [pow_succ]
    exact (Nat.add_le_add_left (one_le_pow₀ h₁) _).trans
      (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hh)
  refine (cutTraces_card e h).trans ?_
  rw [← pow_succ,maskDegree,pow_add h (dK+1),pow_mul h (dK+2)]
  exact Nat.mul_le_mul (h₂ _) (Nat.pow_le_pow_left (h₂ _) _)

end SarnakK.PrimeTransfer
