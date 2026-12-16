module

public import SarnakK.RaisingBridgePivot

/-!
# An ordered coordinate chart on a codimension-one kernel

Delete the pivot, then express every remaining coordinate in units
of the same positive scale. The triangular law is inherited from
the ambient coordinates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Malcev MvPolynomial
open scoped Classical

structure OmitAxis {n : ℕ} (j : Fin n) (r : ℕ) where
  keep : Fin r ↪o Fin n
  skip : ∀ i, keep i ≠ j
  cover : ∀ i, i ≠ j → ∃ k, keep k = i

namespace OmitAxis

variable {n r : ℕ} {j : Fin n}

def of_dim (j : Fin n) (h : n = r+1) : OmitAxis j r := by
  subst n
  exact ⟨j.succAboveOrderEmb,j.succAbove_ne,fun _ h => Fin.exists_succAbove_eq h⟩

variable (a : OmitAxis j r)

def pad {R : Type} [Zero R] (v : Fin r → R) (i : Fin n) :=
  if h : i = j then 0 else v (a.cover i h).choose

theorem pad_keep {R : Type} [Zero R] (v : Fin r → R) (i : Fin r) :
    a.pad v (a.keep i) = v i := by
  rw [pad,dite_eq_right (a.skip i),a.keep.injective (a.cover _ (a.skip i)).choose_spec]

theorem pad_skip {R : Type} [Zero R] (v : Fin r → R) : a.pad v j = 0 := by simp [pad]

theorem cases {P : Fin n → Prop} (hp : P j) (hk : ∀ i, P (a.keep i)) (l : Fin n) : P l := by
  by_cases h : l = j
  · exact h.symm ▸ hp
  obtain ⟨i,rfl⟩ := a.cover l h
  exact hk i

end OmitAxis

variable {p : Presentation} {M : Realization p} {s D r : ℕ}
    {w : HorizontalForm M s D} {j : Fin p.dim}

structure KernelChart (w : HorizontalForm M s D) (j : Fin p.dim) (r : ℕ) where
  size : NilSize M s D
  pivot : w.Pivot j
  indices : OmitAxis j r
  scale : ℕ
  pos : 0 < scale

namespace KernelChart

variable (a : KernelChart w j r)

def read (x : M.G) (i : Fin r) := M.law.coord x (a.indices.keep i) / a.scale

def padded (v : Space r) := a.indices.pad (fun i => a.scale*v i)

def insert (v : Space r) : Space p.dim :=
  Function.update (a.padded v) j (-eval (a.padded v) w.realPoly / (w.coefficient j:ℝ))

theorem insert_keep (v : Space r) (i : Fin r) :
    a.insert v (a.indices.keep i) = a.scale*v i := by
  rw [insert,Function.update_of_ne (a.indices.skip i),padded,a.indices.pad_keep]

theorem insert_skip (v : Space r) :
    a.insert v j = -eval (a.padded v) w.realPoly / (w.coefficient j:ℝ) := by
  rw [insert,Function.update_self]

def realize (v : Space r) : ↥w.kernel := by
  refine ⟨M.law.coord.symm (a.insert v),?_⟩
  apply a.pivot.correct a.size (a.padded v) (a.indices.pad_skip _)
  · intro i hi
    rw [Equiv.apply_symm_apply,insert,Function.update_of_ne hi.ne]
  rw [Equiv.apply_symm_apply,a.insert_skip]

theorem realize_coord (v : Space r) : M.law.coord (a.realize v).val = a.insert v :=
  M.law.coord.apply_symm_apply _

theorem read_eq (x : M.G) (i) : M.law.coord x (a.indices.keep i) = a.scale * a.read x i :=
  (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr a.pos.ne')).symm

theorem realize_read (x : ↥w.kernel) : a.realize (a.read x.val) = x := by
  have he (i) : M.law.coord (a.realize (a.read x.val)).val (a.indices.keep i) =
      M.law.coord x.val (a.indices.keep i) := by
    rw [a.realize_coord,a.insert_keep,← a.read_eq]
  apply Subtype.ext
  apply M.law.coord.injective
  funext i
  refine a.indices.cases (P := fun l => M.law.coord (a.realize (a.read x.val)).val l =
    M.law.coord x.val l) ?_ he i
  apply a.pivot.determine a.size (a.realize _).property x.property
  intro k hk
  obtain ⟨i,rfl⟩ := a.indices.cover k hk.ne
  exact he i

theorem read_realize (v : Space r) : a.read (a.realize v).val = v := by
  funext i
  rw [read,a.realize_coord,a.insert_keep,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr a.pos.ne')]

def coord : ↥w.kernel ≃ Space r where
  toFun x := a.read x.val
  invFun := a.realize
  left_inv := a.realize_read
  right_inv := a.read_realize

theorem coord_val (x : ↥w.kernel) (i) :
    M.law.coord x.val (a.indices.keep i) = a.scale * a.coord x i := a.read_eq x.val i

theorem before (x : ↥w.kernel) (i : Fin r) (hx : ∀ l, l < i → a.coord x l = 0) :
    ∀ k, k < a.indices.keep i → M.law.coord x.val k = 0 := by
  have he (l) (hl : a.indices.keep l < a.indices.keep i) :
      M.law.coord x.val (a.indices.keep l) = 0 := by
    rw [a.coord_val,hx l (a.indices.keep.lt_iff_lt.mp hl),mul_zero]
  intro k
  refine a.indices.cases (P := fun l => l < a.indices.keep i → M.law.coord x.val l = 0)
    ?_ he k
  intro hj
  have hh : M.law.coord x.val j = M.law.coord 1 j := by
    apply a.pivot.determine a.size x.property w.kernel.one_mem
    intro l hl
    obtain ⟨m,rfl⟩ := a.indices.cover l hl.ne
    rw [a.size.identity]
    exact he m (hl.trans hj)
  rw [hh,a.size.identity,Pi.zero_apply]

theorem chain : ChainLaw a.coord := by
  refine ⟨?_,?_⟩
  · funext i
    change M.law.coord 1 (a.indices.keep i) / a.scale = 0
    rw [a.size.identity,Pi.zero_apply,zero_div]
  intro x y i h
  have he := a.size.chain.add x.val y.val (a.indices.keep i)
    (h.imp (a.before x i) (a.before y i))
  change M.law.coord (x.val*y.val) (a.indices.keep i) / a.scale =
    M.law.coord x.val (a.indices.keep i) / a.scale +
    M.law.coord y.val (a.indices.keep i) / a.scale
  rw [he,add_div]

end KernelChart
end SarnakK.PrimeTransfer
