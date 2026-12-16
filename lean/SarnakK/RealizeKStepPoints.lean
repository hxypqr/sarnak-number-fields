module

public import SarnakK.RealizeKThree

/-!
# Recovering integer parameters of cyclic derivative correlations

The residue map is injective on the interval and on its difference
set. The inverse functions are totalized by zero and only evaluated
on their respective supports.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Step

abbrev G (N : ℕ) := ZMod (2*N)

def differences (N : ℕ) := positiveInterval N - positiveInterval N

variable {N : ℕ} {h x : G N} {n m : ℤ}

def inside (x : G N) : Prop := ∃ n ∈ positiveInterval N, modMap N n = x

def valid (h : G N) : Prop := ∃ i ∈ differences N, modMap N i = h

def point (x : G N) := if h : inside x then h.choose else (0:ℤ)

def shift (h : G N) := if e : valid h then e.choose else (0:ℤ)

theorem point_inside (hx : inside x) :
    point x ∈ positiveInterval N ∧ modMap N (point x) = x := by
  rw [point,dite_eq_left hx]
  exact hx.choose_spec

theorem shift_valid (hh : valid h) :
    shift h ∈ differences N ∧ modMap N (shift h) = h := by
  rw [shift,dite_eq_left hh]
  exact hh.choose_spec

theorem point_mod (hn : n ∈ positiveInterval N) : point (modMap N n) = n := by
  have hi : inside (modMap N n) := ⟨n,hn,rfl⟩
  exact (preserved N).injOn (point_inside hi).1 hn (point_inside hi).2

theorem shift_mod (hn : n ∈ differences N) : shift (modMap N n) = n := by
  have hi : valid (modMap N n) := ⟨n,hn,rfl⟩
  obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_sub.mp (shift_valid hi).1
  obtain ⟨c,hc,d,hd,hf⟩ := Finset.mem_sub.mp hn
  have h := (shift_valid hi).2
  rw [← he] at h
  exact he.symm.trans (((preserved N) a ha b hb c hc d hd
    (h.trans (congrArg (modMap N) hf.symm))).trans hf)

theorem valid_of_overlap (hx : inside x) (hy : inside (x+h)) : valid h := by
  obtain ⟨n,hn,en⟩ := hx
  obtain ⟨m,hm,em⟩ := hy
  exact ⟨m-n,Finset.sub_mem_sub hm hn,by rw [map_sub,em,en]; abel⟩

theorem point_add (hx : inside x) (hy : inside (x+h)) :
    point (x+h) = point x + shift h := by
  have hd : modMap N (point (x+h) - point x) = h := by
    rw [map_sub,(point_inside hy).2,(point_inside hx).2]
    abel
  have he := shift_mod (N := N) (Finset.sub_mem_sub (point_inside hy).1 (point_inside hx).1)
  rw [hd] at he
  rw [he]
  abel

theorem inside_mod_add (hn : n ∈ positiveInterval N) (hh : valid h) :
    inside (modMap N n + h) ↔ n + shift h ∈ positiveInterval N := by
  constructor
  · intro h'
    have he := point_add (x := modMap N n) (h := h) ⟨n,hn,rfl⟩ h'
    rw [point_mod hn] at he
    exact he ▸ (point_inside h').1
  intro h'
  exact ⟨_,h',by rw [map_add,(shift_valid hh).2]⟩

theorem extend_average [NeZero N] (w : ℤ → ℂ) :
    (𝔼 x, extendZero (positiveInterval N) (modMap N) w x) =
      (𝔼 n ∈ positiveInterval N, w n) / 2 := by
  rw [Fintype.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,extendZero_sum (preserved N),
    ZMod.card,positive_card,Nat.cast_mul,Nat.cast_ofNat]
  ring

end SarnakK.Hecke.CoordinateInverse.Step
