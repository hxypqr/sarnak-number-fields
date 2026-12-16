module

public import SarnakK.RaisingBridgeVerticalFamily

/-!
# A central-axis exclusion kills a projection kernel

If the left projection is onto, commutating a kernel element with
an arbitrary element in the first copy still gives a kernel element.
For a triangular law this advances the initial zero coordinates.
Descending induction therefore reduces to a central element, where
the single-center condition and axis exclusion finish the argument.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev
open scoped Classical

variable {p : Presentation} {M : Realization p} {s D : ℕ} {j : Fin p.dim}
    {J : Subgroup (M.G × M.G)} {x y z : M.G}

def OntoLeft {G : Type} [Group G] (J : Subgroup (G × G)) := ∀ x, ∃ y, (x,y) ∈ J

def OntoRight {G : Type} [Group G] (J : Subgroup (G × G)) := ∀ y, ∃ x, (x,y) ∈ J

def Free (M : Realization p) (j : Fin p.dim) (J : Subgroup (M.G × M.G)) :=
  ∀ t, (M.law.axis j t,1) ∈ J → t = 0

theorem Free.central (hf : Free M j J) (h : NilSize M s D) (hj : ∀ i, i ≤ j)
    (hs : SingleCenter M j) (hx : (x,1) ∈ J) (hc : ∀ y, Commute x y) : x = 1 := by
  have he : x = M.law.axis j (M.law.coord x j) := by
    apply M.law.coord.injective
    funext i
    rw [GradedGroup.coord_axis]
    rcases lt_or_eq_of_le (hj i) with hi|rfl
    · rw [Pi.single_eq_of_ne hi.ne,hs x hc _ hi]
    rw [Pi.single_eq_same]
  have h₀ := hf (M.law.coord x j) (by rw [← he]; exact hx)
  exact he.trans (by rw [h₀,GradedGroup.axis_zero h.identity])

theorem commutator_low (h : NilSize M s D) (i : Fin p.dim)
    (hx : ∀ j, j < i → M.law.coord x j = 0) (y : M.G) :
    M.law.coord (x*y*(y*x)⁻¹) i = 0 := by
  have hu (j : Fin p.dim) (hj : j ≤ i) : M.law.coord (x*y) j = M.law.coord (y*x) j := by
    rw [h.chain.add x y j (.inl fun l hl => hx l (hl.trans_le hj)),
      h.chain.add y x j (.inr fun l hl => hx l (hl.trans_le hj)),add_comm]
  have he := h.chain.add (x*y*(y*x)⁻¹) (y*x) i
    (.inl (h.chain.tail (fun k hk => hu k hk.le)))
  rw [inv_mul_cancel_right,hu i le_rfl] at he
  exact add_right_cancel (he.symm.trans (zero_add _).symm)

theorem kernel_commutator (hl : OntoLeft J) (hx : (x,1) ∈ J) (y : M.G) :
    (x*y*(y*x)⁻¹,1) ∈ J := by
  obtain ⟨z,hz⟩ := hl y
  simpa only [Prod.mk_mul_mk,Prod.inv_mk,one_mul,mul_one,mul_inv_cancel] using
    J.mul_mem (J.mul_mem hx hz) (J.inv_mem (J.mul_mem hz hx))

theorem Free.kernel (hf : Free M j J) (h : NilSize M s D) (hj : ∀ i, i ≤ j)
    (hs : SingleCenter M j) (hl : OntoLeft J) (hx : (x,1) ∈ J) : x = 1 := by
  suffices aux : ∀ d k : ℕ, d+k = p.dim → ∀ a : M.G, (a,1) ∈ J →
      (∀ i : Fin p.dim, i.val < k → M.law.coord a i = 0) → a = 1 from
    aux p.dim 0 rfl _ hx (fun i hi => (Nat.not_lt_zero _ hi).elim)
  intro d
  induction d with
  | zero =>
    intro k he a ha hz
    apply M.law.coord.injective
    rw [h.identity]
    exact funext fun i => hz i (by have := i.isLt; omega)
  | succ d ih =>
    intro k he a ha hz
    apply hf.central h hj hs ha
    intro b
    have he' := ih (k+1) (by omega) _ (kernel_commutator hl ha b) (fun i hi =>
      commutator_low h i (fun l hl' => hz l (lt_of_lt_of_le hl' (Nat.le_of_lt_succ hi))) b)
    exact mul_inv_eq_one.mp he'

theorem Free.unique (hf : Free M j J) (h : NilSize M s D) (hj : ∀ i, i ≤ j)
    (hs : SingleCenter M j) (hl : OntoLeft J)
    (hx : (x,z) ∈ J) (hy : (y,z) ∈ J) : x = y := by
  apply mul_inv_eq_one.mp
  exact hf.kernel h hj hs hl (by
    simpa only [Prod.mk_mul_mk,Prod.inv_mk,mul_inv_cancel] using J.mul_mem hx (J.inv_mem hy))

end SarnakK.PrimeTransfer.MarkWave.NilPair
