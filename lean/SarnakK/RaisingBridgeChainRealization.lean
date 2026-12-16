module

public import SarnakK.RaisingBridgeChainGroup

/-!
# The integral lattice and presentation of a triangular group

Integrality under the polynomial group operations makes the integer
coordinate points into a subgroup. Successive right multiplication
by generator powers proves generation of every such point.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ChainGroup
open Malcev
open scoped Classical

variable {G : Type} [Group G] {r s D : ℕ} (A : ChainGroup G r s D)

def pointIntegral (x : G) : Prop := ∀ i, ∃ n : ℤ, A.coord x i = n

structure Integral (A : ChainGroup G r s D) : Prop where
  mul : ∀ x y, A.pointIntegral x → A.pointIntegral y → A.pointIntegral (x*y)
  inv : ∀ x, A.pointIntegral x → A.pointIntegral x⁻¹

theorem gen_integral (i : Fin r) : A.pointIntegral (A.gen i) := by
  intro j
  rw [A.gen_coord]
  exact ⟨if j = i then 1 else 0,by by_cases h : j = i <;> simp [h]⟩

theorem closure_integral (h : A.Integral) {x : G}
    (hx : x ∈ Subgroup.closure (Set.range A.gen)) : A.pointIntegral x := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact A.gen_integral i
  | one => exact fun i => ⟨0,by rw [A.chain.zero,Int.cast_zero,Pi.zero_apply]⟩
  | mul x y _ _ hx hy => exact h.mul x y hx hy
  | inv x _ hx => exact h.inv x hx

theorem integral_closure (h : A.Integral) {x : G} (hx : A.pointIntegral x) :
    x ∈ Subgroup.closure (Set.range A.gen) := by
  let Γ := Subgroup.closure (Set.range A.gen)
  have step (k : ℕ) : ∃ y ∈ Γ, ∀ i : Fin r, i.val < k → A.coord y i = A.coord x i := by
    induction k with
    | zero => exact ⟨1,Γ.one_mem,fun i hi => (Nat.not_lt_zero i.val hi).elim⟩
    | succ k ih =>
      obtain ⟨y,hy,he⟩ := ih
      by_cases hk : k < r
      · let i : Fin r := ⟨k,hk⟩
        obtain ⟨m,hm⟩ := hx i
        obtain ⟨n,hn⟩ := A.closure_integral h hy i
        have hg : A.gen i ∈ Γ := Subgroup.subset_closure (Set.mem_range_self i)
        refine ⟨y * A.gen i ^ (m-n),Γ.mul_mem hy (Γ.zpow_mem hg _),?_⟩
        intro j hj
        have hle : j ≤ i := Nat.le_of_lt_succ hj
        rw [← A.path_int,A.chain.add _ _ j (.inr fun l hl => by
          rw [A.path_coord i _ l (hl.trans_le hle).le,ite_eq_right (hl.trans_le hle).ne]),
          A.path_coord i _ j hle]
        rcases lt_or_eq_of_le hle with hlt|heq
        · rw [ite_eq_right hlt.ne,add_zero,he j hlt]
        rw [heq,ite_eq_left rfl,hn,hm,Int.cast_sub]
        ring
      exact ⟨y,hy,fun i _ => he i (by omega)⟩
  obtain ⟨y,hy,he⟩ := step r
  have hyx := A.coord.injective (funext fun i => he i i.isLt)
  exact hyx ▸ hy

def presentation (L : ℝ) (hL : 0 ≤ L) : Presentation := ⟨r,A.chart,s,L,hL⟩

theorem shift_power (x : G) (i : Fin r) (n : ℤ) :
    A.coord (x * A.gen i ^ n) = A.chart.shift i (A.coord x) n := by
  change _ = coords (A.shiftPoly i) _
  rw [A.shift_eq,Equiv.symm_apply_apply,A.path_int]

def realization (L : ℝ) (hL : 0 ≤ L) : Realization (A.presentation L hL) where
  G := G
  group := inferInstance
  law := A.graded
  gen := A.gen
  shift x i := by
    change A.coord (x * A.gen i) = A.chart.shift i (A.coord x) 1
    simpa using A.shift_power x i 1

theorem exact_action (L : ℝ) (hL : 0 ≤ L) : (A.realization L hL).Exact := by
  refine ⟨?_,A.shift_power⟩
  intro (x : G) (y : G)
  change coords A.diffPoly (Sum.elim (A.coord x) (A.coord y)) = A.coord (x*y⁻¹)
  rw [A.diff_eq,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem model (h : A.Integral) (L : ℝ) (hL : 0 ≤ L) : IntegralModel (A.realization L hL) := by
  refine ⟨A.exact_action L hL,?_,A.gen_coord,?_⟩
  · intro i j hij
    exact Nat.pow_le_pow_right (by omega : 0 < s+1) hij
  intro x
  exact ⟨A.closure_integral h,A.integral_closure h⟩

end SarnakK.PrimeTransfer.ChainGroup
