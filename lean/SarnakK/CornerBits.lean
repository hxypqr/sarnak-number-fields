module

public import SarnakK.CornerAverage

/-!
# Reading a finite colour at every nonempty face of a cube
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {n : ℕ}

abbrev BitFace (s : ℕ) := {b : Fin s → Bool // ∃ i, b i = true}

def faceSum : {s : ℕ} → (Fin s → Bool) → List G → G
  | 0, _, _ => 0
  | n+1, b, t => (if b 0 then t.headD 0 else 0) + faceSum (fun i : Fin n => b i.succ) t.tail

theorem faceSum_read (b : Fin n → Bool) (hb : ∃ i, b i = true)
    {w : G → ℂ} (hw : UnitTest w) :
    Dual n (fun t x => w (x+faceSum b t)) := by
  induction n with
  | zero =>
    obtain ⟨i,_⟩ := hb
    exact Fin.elim0 i
  | succ n ih =>
    by_cases h : b 0 = true
    · have hu (t : List G) : UnitTest (fun x => w (x+faceSum (fun i : Fin n => b i.succ) t)) :=
        fun x => hw _
      refine ⟨_,hu,fun a => ⟨_,Dual.trivial n,?_⟩⟩
      intro t x
      simp [faceSum,h,add_assoc]
    have hx : ∃ i : Fin n, b i.succ = true := by
      obtain ⟨i,hi⟩ := hb
      cases i using Fin.cases with
      | zero => exact (h hi).elim
      | succ i => exact ⟨i,hi⟩
    refine ⟨fun _ _ => 1,fun _ _ => by simp,fun a => ⟨_,ih (fun i => b i.succ) hx,?_⟩⟩
    intro t x
    simp [faceSum,h]

theorem Dual.all_factors {I : Type} [Fintype I] {D : I → List G → G → ℂ}
    (hD : ∀ i, Dual n (D i)) : Dual n (fun t x => ∏ i, D i t x) := by
  generalize (Finset.univ : Finset I) = T
  induction T using Finset.induction_on with
  | empty => simpa using (Dual.trivial n (G := G))
  | @insert i T hi ih =>
    simpa only [Finset.prod_insert hi] using (hD i).product ih

variable {α : Type}

def faceColours (π : G → α) (n : ℕ) (t : List G) (x : G) : BitFace n → α :=
  fun b => π (x + faceSum b.val t)

theorem dual_colour (π : G → α) (a : BitFace n → α) :
    Dual n (fun t x => if faceColours π n t x = a then 1 else 0) := by
  let f (i : BitFace n) (z : G) : ℂ := if π z = a i then 1 else 0
  have h (i) : UnitTest (f i) := by intro z; unfold f; split <;> simp
  have hp := Dual.all_factors fun i : BitFace n => faceSum_read i.val i.property (h i)
  convert hp using 1
  funext t x
  by_cases he : faceColours π n t x = a
  · rw [ite_eq_left he]
    symm
    exact Finset.prod_eq_one fun i _ => ite_eq_left (congrFun he i)
  rw [ite_eq_right he]
  obtain ⟨b,hb⟩ := Function.ne_iff.mp he
  exact (Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)).symm

end SarnakK.DifferenceLaw
