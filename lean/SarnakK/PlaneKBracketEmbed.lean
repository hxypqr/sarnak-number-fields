module

public import SarnakK.PlaneKBracketEnergy
public import SarnakK.PlaneKBracketBSG
public import SarnakK.PlaneKBracketPhase
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Embedding mixed integer quadruples into a cyclic graph
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

abbrev Tuple := ℤ × ℤ × ℤ × ℤ

def admissible (A B C D : Finset ℤ) (t : Tuple) : Prop :=
  t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2.1 ∈ C ∧ t.2.2.2 ∈ D ∧
    t.1 + t.2.1 = t.2.2.1 + t.2.2.2

def inWindow (N : ℕ) (A : Finset ℤ) : Prop := A ⊆ Finset.Ioo (-(N:ℤ)) (N:ℤ)

def residues (M : ℕ) [NeZero M] (A : Finset ℤ) := A.image fun x : ℤ => (x : ZMod M)

def lifted (M : ℕ) [NeZero M] (A : Finset ℤ) (f : ℤ → Target d) :=
  graph (f ∘ ZMod.valMinAbs) (residues M A)

variable [NeZero M] {A B C D : Finset ℤ}

theorem recover (hm : 2*N ≤ M) (ha : inWindow N A) {x : ℤ} (hx : x ∈ A) :
    (x:ZMod M).valMinAbs = x := by
  have hi := Finset.mem_Ioo.mp (ha hx)
  exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by constructor <;> omega⟩

theorem lifted_mem (hm : 2*N ≤ M) (ha : inWindow N A)
    (f : ℤ → Target d) {x : ℤ} (hx : x ∈ A) : ((x:ZMod M),f x) ∈ lifted M A f := by
  have hx' : (x:ZMod M) ∈ residues M A := by
    unfold residues
    rw [Finset.mem_image]
    exact ⟨x,hx,rfl⟩
  have h := Finset.mem_image_of_mem (fun t : ZMod M => (t,f t.valMinAbs)) hx'
  rwa [recover hm ha hx] at h

theorem lifted_size (M : ℕ) [NeZero M] (A : Finset ℤ) (f : ℤ → Target d) :
    (lifted M A f).card ≤ M := by
  rw [lifted,graph_card]
  exact (Finset.card_le_univ (residues M A)).trans_eq (ZMod.card M)

variable {f g h j : ℤ → Target d} {Q : Finset Tuple}

theorem count_mixed (hm : 2*N ≤ M) (ha : inWindow N A) (hb : inWindow N B)
    (hc : inWindow N C) (hd : inWindow N D)
    (hq : ∀ t ∈ Q, admissible A B C D t)
    (he : ∀ t ∈ Q, f t.1 + g t.2.1 = h t.2.2.1 + j t.2.2.2) :
    Q.card ≤ mixed (lifted M A f) (lifted M B g) (lifted M C h) (lifted M D j) := by
  let p (t : Tuple) := ((((t.1:ZMod M),f t.1),((t.2.1:ZMod M),g t.2.1)),
    ((t.2.2.1:ZMod M),h t.2.2.1),((t.2.2.2:ZMod M),j t.2.2.2))
  unfold mixed collisions
  apply Finset.card_le_card_of_injOn p
  · intro t ht
    obtain ⟨ha',hb',hc',hd',hs⟩ := hq t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨lifted_mem hm ha _ ha',lifted_mem hm hb _ hb'⟩,Finset.mem_product.mpr
      ⟨lifted_mem hm hc _ hc',lifted_mem hm hd _ hd'⟩⟩,Prod.ext ?_ (he _ ht)⟩
    change (t.1:ZMod M)+t.2.1 = (t.2.2.1:ZMod M)+t.2.2.2
    exact_mod_cast congrArg (fun n : ℤ => (n:ZMod M)) hs
  let q (s : ((ZMod M × Target d) × ZMod M × Target d) ×
      (ZMod M × Target d) × ZMod M × Target d) : Tuple :=
    (s.1.1.1.valMinAbs,s.1.2.1.valMinAbs,s.2.1.1.valMinAbs,s.2.2.1.valMinAbs)
  have hp (t) (ht : t ∈ Q) : q (p t) = t := by
    obtain ⟨ha',hb',hc',hd',_⟩ := hq t ht
    simp only [p,q,recover hm ha ha',recover hm hb hb',recover hm hc hc',recover hm hd hd']
  exact fun t ht u hu htu => (hp t ht).symm.trans ((congrArg q htu).trans (hp u hu))

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
