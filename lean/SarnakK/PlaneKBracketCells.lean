module

public import SarnakK.PlaneKBracketLinear
public import SarnakK.CornerColour

/-!
# A large patch of nearby bracket coordinates
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

theorem large_fiber {X Y : Type} [Fintype Y] [Nonempty Y] (A : Finset X) (f : X → Y) :
    ∃ y : Y, ∃ B ⊆ A, A.card ≤ Fintype.card Y * B.card ∧ ∀ x ∈ B, f x = y := by
  let cell (y : Y) := A.filter (fun x => f x = y)
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ (fun t => (cell t).card)
    Finset.univ_nonempty
  refine ⟨y,cell y,Finset.filter_subset _ _,?_,fun _ hx => (Finset.mem_filter.mp hx).2⟩
  have h : A ⊆ Finset.univ.biUnion cell := fun x hx =>
    Finset.mem_biUnion.mpr ⟨f x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  exact (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum hy).trans (by simp)))

def cellCost (k : ℕ) := (7+4*k)*k

theorem cell_bound (k : ℕ) : (2*(32*9^k)+1)^k ≤ 2^cellCost k := by
  rw [cellCost,pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  rw [pow_add,pow_mul]
  have h : 9^k ≤ (2^4:ℕ)^k := Nat.pow_le_pow_left (by decide) _
  have h' : 1 ≤ (2^4:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  omega

theorem coordinate_cluster (M : ℕ) (l : Fin k → ℤ) (A : Finset ℤ) :
    ∃ B ⊆ A, A.card ≤ 2^cellCost k * B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, ‖coordinates M l x - coordinates M l y‖ ≤ scale k := by
  let m := 32*9^k
  obtain ⟨π,hπ⟩ := Malcev.unit_interval_colour (show 0 < m by unfold m; positivity)
  obtain ⟨u,B,hB,hb,h⟩ := large_fiber A (fun x i => π (coordinates M l x i))
  refine ⟨B,hB,hb.trans ?_,fun x hx y hy => ?_⟩
  · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (cell_bound k)
  have hw : scale k = (m:ℝ)⁻¹ := by simp [m,scale,one_div]
  rw [hw]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact hπ _ _ ((bracket_abs _).trans (by norm_num)) ((bracket_abs _).trans (by norm_num))
    (congrFun ((h x hx).trans (h y hy).symm) i)

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
