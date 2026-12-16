module

public import SarnakK.PlaneKHeisGroup

/-!
# Ordered lattice coordinates and the two-step grading
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Heisenberg
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

variable {r D : ℕ}

def left (i : Fin r) : Fin (r+r+1) := ⟨i.val,by omega⟩
def right (i : Fin r) : Fin (r+r+1) := ⟨r+i.val,by omega⟩
def centre (r : ℕ) : Fin (r+r+1) := ⟨r+r,by omega⟩

theorem index_cases (j : Fin (r+r+1)) :
    (∃ i : Fin r, j = left i) ∨ (∃ i : Fin r, j = right i) ∨ j = centre r := by
  by_cases h : j.val < r
  · exact .inl ⟨⟨j.val,h⟩,rfl⟩
  by_cases h' : j.val < r+r
  · refine .inr (.inl ⟨⟨j.val-r,by omega⟩,Fin.ext ?_⟩)
    simp only [right]
    omega
  refine .inr (.inr (Fin.ext ?_))
  simp only [centre]
  omega

theorem left_ne (i : Fin r) : left i ≠ centre r := by
  intro h
  have hh := congrArg Fin.val h
  simp only [left,centre] at hh
  omega

theorem right_ne (i : Fin r) : right i ≠ centre r := by
  intro h
  have hh := congrArg Fin.val h
  simp only [right,centre] at hh
  omega

def weight (j : Fin (r+r+1)) := if j = centre r then 2 else 1

def atIndex (a : H r) (j : Fin (r+r+1)) :=
  if h : j.val < r then a.x ⟨j.val,h⟩
  else if h' : j.val < r+r then a.y ⟨j.val-r,by omega⟩
  else a.z

theorem at_left (a : H r) (i : Fin r) : atIndex a (left i) = a.x i := by
  simp [atIndex,left,i.isLt]

theorem at_right (a : H r) (i : Fin r) : atIndex a (right i) = a.y i := by
  simp [atIndex,right,i.isLt]

theorem at_centre (a : H r) : atIndex a (centre r) = a.z := by
  simp [atIndex,centre]

def coord (r : ℕ) : H r ≃ Space (r+r+1) where
  toFun := atIndex
  invFun v := ⟨v ∘ left,v ∘ right,v (centre r)⟩
  left_inv a := H.ext (funext (at_left a)) (funext (at_right a)) (at_centre a)
  right_inv v := by
    funext j
    rcases index_cases j with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
    · exact at_left _ _
    · exact at_right _ _
    exact at_centre _

theorem coord_one (r : ℕ) : coord r 1 = 0 := by
  funext j
  rcases index_cases j with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
  · exact at_left _ _
  · exact at_right _ _
  exact at_centre _

theorem sorted (r : ℕ) : Monotone (@weight r) := by
  intro i j h
  unfold weight
  split_ifs with hi hj
  · exact le_rfl
  · exact (hj (Fin.ext (show j.val = r+r by
      have hh : i.val = r+r := congrArg Fin.val hi
      omega))).elim
  · decide
  exact le_rfl

theorem integral (a : H r) :
    ChainLaw.IntegralAt (coord r) a ↔
      ∃ (m n : Fin r → ℤ) (l : ℤ), a = ⟨embed m,embed n,l⟩ := by
  constructor
  · intro h
    change ∀ j, ∃ z : ℤ, atIndex a j = z at h
    choose m hm using fun i => h (left i)
    choose n hn using fun i => h (right i)
    obtain ⟨l,hl⟩ := h (centre r)
    exact ⟨m,n,l,H.ext (funext fun i => (at_left a i).symm.trans (hm i))
      (funext fun i => (at_right a i).symm.trans (hn i)) ((at_centre a).symm.trans hl)⟩
  rintro ⟨m,n,l,rfl⟩ j
  rcases index_cases j with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
  · exact ⟨m i,at_left _ _⟩
  · exact ⟨n i,at_right _ _⟩
  exact ⟨l,at_centre _⟩

theorem closed (r : ℕ) : ChainLaw.Closed (coord r) := by
  intro a b ha hb
  obtain ⟨m,n,l,rfl⟩ := (integral a).mp ha
  obtain ⟨m',n',l',rfl⟩ := (integral b).mp hb
  refine (integral _).mpr ⟨m+m',n+n',l+l'+∑ i, n i*m' i,?_⟩
  rw [embed_add,embed_add,Int.cast_add,Int.cast_add,← pair_embed]
  rfl

end SarnakK.Hecke.CoordinateInverse.Heisenberg
