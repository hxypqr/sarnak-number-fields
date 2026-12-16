module

public import SarnakK.RaisingBridgeFirstJet
public import SarnakK.RaisingBridgeVerticalRational

/-!
# Linear centrality equations in velocity coordinates

It suffices to commute with the lattice generators. The conjugation
polynomials supply the rows of the system via their linear terms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open PowerPath MarkWave.Lifting

variable {p : Presentation} {M : Realization p} {s D r : ℕ}

namespace CentralDirections
open MvPolynomial Horizontal KernelGrowth


theorem commutes_all (h : NilSize M s D) {x : M.G} (hx : ∀ j, Commute (M.gen j) x) :
    ∀ y, Commute x y := by
  have hl (j : Fin p.dim) (t : ℝ) : Commute (line M j t) x := by
    let u : PowerFlow M (M.gen j) :=
      ⟨linePoly (p := p) j,fun n i => by rw [← line_int j h.exactAction,line_coord]⟩
    exact u.commute (hx j) t
  intro y
  have step (k : ℕ) : ∃ z, Commute x z ∧
      ∀ i : Fin p.dim, i.val < k → M.law.coord z i = M.law.coord y i := by
    induction k with
    | zero => exact ⟨1,Commute.one_right _,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨z,hz,he⟩ := ih
      by_cases hk : k < p.dim
      · let j : Fin p.dim := ⟨k,hk⟩
        let t := M.law.coord y j - M.law.coord z j
        obtain ⟨h₁,h₂⟩ := h.change_axis z j t
        refine ⟨z*line M j t,hz.mul_right (hl _ _).symm,?_⟩
        intro i hi
        rcases lt_or_eq_of_le (show i ≤ j from Nat.le_of_lt_succ hi) with hij|hij
        · rw [h₁ i hij,he i hij]
        rw [hij,h₂,show t = _ from rfl,add_sub_cancel]
      exact ⟨z,hz,fun i _ => he i (by omega)⟩
  obtain ⟨z,hz,he⟩ := step p.dim
  have hy : z = y := M.law.coord.injective (funext fun i => he _ i.isLt)
  exact hy ▸ hz

variable (M : Realization p) (j : Fin p.dim)

def first : Fin p.dim ⊕ Fin p.dim → MvPolynomial (Fin p.dim) ℚ :=
  Sum.elim (fun i => C ((Pi.single j (1:ℚ) : Fin p.dim → ℚ) i)) X

def second : Fin p.dim ⊕ Fin p.dim → MvPolynomial (Fin p.dim) ℚ :=
  Sum.elim (fun i => bind₁ (first j) (M.law.mulPoly i))
    (fun i => C (eval (Pi.single j (1:ℚ)) (M.law.invPoly i)))

def conjugate (i : Fin p.dim) := bind₁ (second M j) (M.law.mulPoly i)

def action : M.G →* M.G := (MulAut.conj (M.gen j)).toMonoidHom

theorem action_eq (x : M.G) : action M j x = M.gen j * x * (M.gen j)⁻¹ :=
  MulAut.conj_apply _ _

variable {M}

theorem degree (h : NilSize M s D) (i : Fin p.dim) :
    (conjugate M j i).totalDegree ≤ kernelOrder s := by
  have h₁ (k) : (first j k).totalDegree ≤ 1 := by
    rcases k with k|k
    · rw [first,Sum.elim_inl,totalDegree_C]; omega
    rw [first,Sum.elim_inr,totalDegree_X]
  have h₂ (k) : (second M j k).totalDegree ≤ s+1 := by
    rcases k with k|k
    · exact (substitution_degree _ h₁ _).trans
        (by rw [mul_one]; exact (h.mul k).degree.trans (Nat.le_succ _))
    rw [second,Sum.elim_inr,totalDegree_C]; omega
  exact (substitution_degree _ h₂ _).trans
    (Nat.mul_le_mul_right _ ((h.mul i).degree.trans (Nat.le_succ _)))

theorem first_eval (h : NilSize M s D) (x : M.G) :
    (fun i => (first j i).eval₂ (algebraMap ℚ ℝ) (M.law.coord x)) =
      Sum.elim (M.law.coord (M.gen j)) (M.law.coord x) := by
  funext k
  rcases k with i|i
  · rw [first,Sum.elim_inl,eval₂_C,Sum.elim_inl,h.gen]
    by_cases hi : i = j <;> simp [hi]
  rw [first,Sum.elim_inr,eval₂_X,Sum.elim_inr]

theorem second_eval (h : NilSize M s D) (x : M.G) :
    (fun i => (second M j i).eval₂ (algebraMap ℚ ℝ) (M.law.coord x)) =
      Sum.elim (M.law.coord (M.gen j*x)) (M.law.coord (M.gen j)⁻¹) := by
  funext k
  rcases k with i|i
  · rw [second,Sum.elim_inl,rational_substitute,first_eval j h,Sum.elim_inl,M.law.mulLaw]
  rw [second,Sum.elim_inr,eval₂_C,eval₂_comp,Sum.elim_inr,M.law.invLaw,h.gen]
  congr 1
  funext k
  by_cases hk : k = j <;> simp [hk]

theorem evaluate (h : NilSize M s D) (x : M.G) (i) :
    M.law.coord (action M j x) i =
      (conjugate M j i).eval₂ (algebraMap ℚ ℝ) (M.law.coord x) := by
  rw [action_eq,conjugate,rational_substitute,second_eval j h,M.law.mulLaw]

def entry (M : Realization p) (k : Fin p.dim × Fin p.dim) (i : Fin p.dim) : ℝ :=
  algebraMap ℚ ℝ ((conjugate M k.1 k.2).coeff (Finsupp.single i 1)) -
    if i = k.2 then 1 else 0

theorem central_iff (h : NilSize M s D) {x : M.G} (u : PowerFlow M x) :
    (∀ y, Commute x y) ↔
      ∀ k, ∑ i, entry M k i * u.velocity i = 0 := by
  have he (j : Fin p.dim) :
      Commute (M.gen j) x ↔ ∀ i, ∑ l, entry M (j,i) l * u.velocity l = 0 := by
    change M.gen j*x = x*M.gen j ↔ _
    rw [← mul_inv_eq_iff_eq_mul,← action_eq]
    exact u.fixed_iff h _ _ (evaluate j h)
  exact ⟨fun hx k => (he k.1).mp (hx _).symm k.2,
    fun hx => commutes_all h (fun j => (he j).mpr fun i => hx (j,i))⟩

end CentralDirections
end SarnakK.PrimeTransfer
