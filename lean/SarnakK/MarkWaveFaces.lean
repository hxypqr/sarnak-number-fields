module

public import SarnakK.MarkWaveBoundary

/-!
# Arbitrary arrangements of linear cuts

The union bound here is on sites, so the contribution of cells cut
by k boundaries is linear in k. The same fixed mesh works for every
arrangement with this many faces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
variable {N H k : ℕ} {L : Type} {π : ↥(cube e N) → L}

theorem Fine.crossings (h : Fine e H π) (hH : 0 < H) (hN : H ≤ N)
    (u : LinearCut K) :
    (Finset.univ.filter (crosses π u)).card * H ≤ 3^dK * Fintype.card ↥(cube e N) := by
  have : Nonempty J := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i : J => |u.1 (timeBasis e i)|) Finset.univ_nonempty
  let T := Finset.univ.filter (crosses π u)
  let m := N/H + 1
  have h₁ : N < H*m := Nat.lt_mul_div_succ N hH
  have h₂ : H*m ≤ 2*N := by
    unfold m
    rw [mul_add,mul_one]
    exact (Nat.add_le_add (Nat.mul_div_le N H) hN).trans_eq (two_mul N).symm
  have hl (l : Fin H) : l.val*m ≤ 2*N := (Nat.mul_le_mul_right _ l.isLt.le).trans h₂
  let f := fun x : ↥T × Fin H =>
    (⟨rayShift e j x.1.val.val (x.2.val*m),ray_mem j (hl x.2) x.1.val⟩ : ↥(cube e (3*N)))
  have aux (x y : ↥T × Fin H) (he : f x = f y) : y.2.val ≤ x.2.val := by
    have hv := h.ray_unique hH (fun i => hj i (Finset.mem_univ i))
      (Finset.mem_filter.mp x.1.property).2 (Finset.mem_filter.mp y.1.property).2
      (a := x.2.val*m) (b := y.2.val*m) (congrArg Subtype.val he)
    by_contra! hn
    have hm := Nat.mul_le_mul_left H (Nat.mul_le_mul_right m hn)
    rw [Nat.succ_mul,mul_add] at hm
    omega
  have hi : Function.Injective f := by
    intro x y he
    have hv := Nat.le_antisymm (aux y x he.symm) (aux x y he)
    have hh : rayShift e j x.1.val.val (x.2.val*m) =
        rayShift e j y.1.val.val (y.2.val*m) := congrArg Subtype.val he
    rw [hv,rayShift,rayShift] at hh
    exact Prod.ext (Subtype.ext (Subtype.ext (add_right_cancel hh))) (Fin.ext hv)
  have hc := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,card_cube,mul_pow] using hc

def mixed (π : ↥(cube e N) → L) (u : Fin k → LinearCut K) :=
  Finset.univ.biUnion fun i => Finset.univ.filter (crosses π (u i))

theorem Fine.mixed_card (h : Fine e H π) (hH : 0 < H) (hN : H ≤ N)
    (u : Fin k → LinearCut K) :
    (mixed π u).card * H ≤ k * (3^dK * Fintype.card ↥(cube e N)) := by
  unfold mixed
  refine (Nat.mul_le_mul_right H Finset.card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun i _ => h.crossings hH hN (u i))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem outside_mixed {u : Fin k → LinearCut K} {x y : ↥(cube e N)}
    (h : x ∉ mixed π u) (he : π x = π y) (i : Fin k) :
    cutAt (u i) x.val ↔ cutAt (u i) y.val := by
  by_contra hn
  exact h (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,
    Finset.mem_filter.mpr ⟨Finset.mem_univ x,y,he,hn⟩⟩)

end SarnakK.PrimeTransfer.MarkWave
