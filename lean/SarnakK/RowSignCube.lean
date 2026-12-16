module

public import SarnakK.RowSignSubgroup

/-!
# Directional Gowers averages with subgroup increments
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- A directional cube average. The order of the increments is immaterial. -/
def subgroupCube : List (AddSubgroup G) → (G → ℂ) → ℝ
  | [], f => (𝔼 x, f x).re
  | H :: L, f => 𝔼 h : ↥H, subgroupCube L (multiplicativeDiff f h.val)

theorem subgroupCube_one (H : AddSubgroup G) (f : G → ℂ) :
    subgroupCube [H] f = subgroupEnergy H f := by
  rw [subgroupEnergy_diff]
  rfl

omit [Fintype G] in
theorem subgroup_diff_commute (f : G → ℂ) (a b : G) :
    multiplicativeDiff (multiplicativeDiff f a) b =
    multiplicativeDiff (multiplicativeDiff f b) a := by
  funext x
  simp only [multiplicativeDiff,map_mul,starRingEnd_self_apply,add_right_comm x b a]
  ring

omit [Fintype G] in
theorem subgroup_diff_unit (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (a x : G) :
    ‖multiplicativeDiff f a x‖ ≤ 1 := by
  simp only [multiplicativeDiff,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hf _)).trans (hf _)

theorem subgroupCube_last (L : List (AddSubgroup G)) (H : AddSubgroup G) (f : G → ℂ) :
    subgroupCube (L ++ [H]) f = 𝔼 h : ↥H, subgroupCube L (multiplicativeDiff f h.val) := by
  induction L generalizing f with
  | nil => rfl
  | cons K L ih =>
    simp only [List.cons_append,subgroupCube,ih]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun h _ => Finset.expect_congr rfl fun k _ => ?_
    rw [subgroup_diff_commute]

theorem subgroupCube_top (L : List (AddSubgroup G)) (f : G → ℂ) :
    subgroupCube (⊤ :: L) f = 𝔼 h : G, subgroupCube L (multiplicativeDiff f h) :=
  Fintype.expect_equiv AddSubgroup.topEquiv.toEquiv _ _ (fun _ => rfl)

theorem subgroupCube_full (n : ℕ) (f : G → ℂ) :
    subgroupCube (List.replicate (n+1) ⊤) f = gowersPower n f := by
  induction n generalizing f with
  | zero => rw [List.replicate_one,subgroupCube_one,subgroupEnergy_top,gowersPower]
  | succ n ih =>
    rw [List.replicate_succ,subgroupCube_top,gowersPower]
    exact Finset.expect_congr rfl fun h _ => ih _

theorem subgroupCube_last_anti (L : List (AddSubgroup G)) {H K : AddSubgroup G}
    (h : H ≤ K) (f : G → ℂ) :
    subgroupCube (L ++ [K]) f ≤ subgroupCube (L ++ [H]) f := by
  induction L generalizing f with
  | nil => exact (subgroupCube_one K f).le.trans ((subgroupEnergy_anti h f).trans
      (subgroupCube_one H f).symm.le)
  | cons A L ih =>
    simp only [List.cons_append,subgroupCube]
    exact Finset.expect_le_expect fun _ _ => ih _

theorem subgroupCube_anti (L : List (AddSubgroup G)) (n : ℕ) {H K : AddSubgroup G}
    (h : H ≤ K) (f : G → ℂ) :
    subgroupCube (List.replicate n K ++ L) f ≤ subgroupCube (List.replicate n H ++ L) f := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]
    have h₁ := subgroupCube_last_anti (List.replicate n K ++ L) h f
    rw [subgroupCube_last,subgroupCube_last] at h₁
    rw [subgroupCube,subgroupCube]
    exact h₁.trans (Finset.expect_le_expect fun _ _ => ih _)

theorem subgroupCube_last_average {ι : Type} [Fintype ι] [Nonempty ι]
    (L : List (AddSubgroup G)) (H : ι → AddSubgroup G)
    (ht : Pairwise fun i j => H i ⊔ H j = ⊤) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i, subgroupCube (L ++ [H i]) f) ≤ subgroupCube (⊤ :: L) f + 1 / (Fintype.card ι : ℝ) := by
  induction L generalizing f with
  | nil =>
    simpa only [List.nil_append,subgroupCube_one,subgroupEnergy_top] using
      subgroupEnergy_average H ht f hf
  | cons K L ih =>
    have he : subgroupCube (⊤ :: K :: L) f = subgroupCube (K :: (L ++ [⊤])) f :=
      (subgroupCube_last (K :: L) ⊤ f).symm
    rw [he]
    simp only [List.cons_append,subgroupCube]
    rw [Finset.expect_comm]
    refine (Finset.expect_le_expect (fun k _ => ih (multiplicativeDiff f k.val)
      (subgroup_diff_unit f hf k.val))).trans_eq ?_
    simp only [subgroupCube_last,subgroupCube,Finset.expect_add_distrib,Fintype.expect_const]

end SarnakK
