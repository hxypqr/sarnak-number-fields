module

public import SarnakK.MarkWaveCentralEstimate

/-!
# The central axis in the first factor of a self-product
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Lifting Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M N : ℕ}

namespace CentralData

variable (A : X.CentralData s M)

include A in
theorem one_le : 1 ≤ M := by
  obtain ⟨_,hm,hp,_⟩ := A.lattice
  exact hp.trans_le hm

def enlarge (h : M ≤ N) : X.CentralData s N where
  positive := A.positive
  bound := A.bound
  law := A.law.mono le_rfl h
  lattice := by
    obtain ⟨m,hm,hp,hL⟩ := A.lattice
    exact ⟨m,hm.trans h,hp,hL⟩
  Z := A.Z
  j := A.j
  axis := A.axis

def leftLine : CentralLine (X.product X).lattice where
  z t := (A.Z.z t,1)
  zero := Prod.ext A.Z.zero rfl
  add t u := Prod.ext (A.Z.add t u) (one_mul _).symm
  central t x := Prod.ext (A.Z.central t x.1) ((one_mul _).trans (mul_one _).symm)
  integral n := ⟨A.Z.integral n,X.lattice.one_mem⟩

def pair : (X.product X).CentralData s M where
  positive := by rintro (i|i) <;> exact A.positive i
  bound := by rintro (i|i) <;> exact A.bound i
  law := by
    refine ⟨?_,?_⟩
    · funext i
      rcases i with i|i <;> exact congrFun A.law.zero i
    rintro (i|i)
    · exact A.law.factor A.one_le (MonoidHom.fst X.G X.G) Sum.inl_injective (fun _ _ => rfl) i
    exact A.law.factor A.one_le (MonoidHom.snd X.G X.G) Sum.inr_injective (fun _ _ => rfl) i
  lattice := by
    obtain ⟨m,hm,hp,hL⟩ := A.lattice
    refine ⟨m,hm,hp,⟨?_,?_⟩⟩
    · rintro x ⟨hx,hy⟩ (i|i)
      · exact hL.denominator x.1 hx i
      exact hL.denominator x.2 hy i
    intro x hx
    exact ⟨hL.multiples x.1 (fun i => hx (.inl i)),hL.multiples x.2 (fun i => hx (.inr i))⟩
  Z := A.leftLine
  j := Sum.inl A.j
  axis t i := by
    rcases i with i|i
    · refine Eq.trans (A.axis t i) ?_
      split_ifs with hi hh hh
      · rfl
      · exact (hh (congrArg Sum.inl hi)).elim
      · exact (hi (Sum.inl.inj hh)).elim
      · rfl
    rw [ite_eq_right (show Sum.inr i ≠ Sum.inl A.j from Sum.inr_ne_inl)]
    exact congrFun A.law.zero i

end CentralData

theorem pair_dim (X : PolynomialSpace e) : Fintype.card (X.product X).I = 2 * Fintype.card X.I := by
  change Fintype.card (X.I ⊕ X.I) = _
  rw [Fintype.card_sum,two_mul]

theorem pair_first (X : PolynomialSpace e) (x : (X.product X).G) :
    ‖X.coord x.1‖ ≤ ‖(X.product X).coord x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm ((X.product X).coord x) (Sum.inl i)

theorem pair_second (X : PolynomialSpace e) (x : (X.product X).G) :
    ‖X.coord x.2‖ ≤ ‖(X.product X).coord x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm ((X.product X).coord x) (Sum.inr i)

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
