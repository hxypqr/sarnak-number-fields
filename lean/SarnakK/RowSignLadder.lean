module

public import SarnakK.RowSignTransit

/-!
# Fifty-one controlled comparison enlargements at explicit polynomial cost
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open TwoStep
open ColourMatrix (column)
variable {r d : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "Zr" => (Fin r → ℤ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

variable {e : Coordinates K}

/-- Keep the schedule abstract during the long iteration, so that
the kernel never needs to normalize the numerical powers at step 51. -/
structure Ladder (B T : ℝ) (s : ℕ) where
  cost : ℕ → ℝ
  deg : ℕ → ℕ
  initial : cost 0 = mergePrice B T s
  start : deg 0 = s+s
  advance : ∀ j, cost (j+1) = transitPrice B (cost j) (deg j)
  next : ∀ j, deg (j+1) = (deg j+deg j)+(deg j+deg j)

def ladder (B T : ℝ) (s : ℕ) : Ladder B T s :=
  let v : ℕ → ℝ × ℕ := Nat.rec (motive := fun _ => ℝ × ℕ) (mergePrice B T s,s+s)
    fun _ w => (transitPrice B w.1 w.2,(w.2+w.2)+(w.2+w.2))
  ⟨fun j => (v j).1,fun j => (v j).2,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

variable {B T : ℝ} {s : ℕ} {A : Stage e r}

theorem Ladder.floor (D : Ladder B T s) (hb : 0 ≤ B) (ht : 1 ≤ T) (j : ℕ) :
    T ≤ D.cost j := by
  induction j with
  | zero => rw [D.initial]; exact mergePrice_ge hb ht _
  | succ j ih =>
    rw [D.advance]
    exact ih.trans ((mergePrice_ge hb (ht.trans ih) _).trans (transitPrice_ge hb (ht.trans ih) _))

theorem Ladder.mono (D : Ladder B T s) (hb : 0 ≤ B) (ht : 1 ≤ T) : Monotone D.cost := by
  apply monotone_nat_of_le_succ
  intro j
  rw [D.advance]
  have hj := ht.trans (D.floor hb ht j)
  exact (mergePrice_ge hb hj _).trans (transitPrice_ge hb hj _)

theorem Ladder.degree_mono (D : Ladder B T s) : Monotone D.deg := by
  apply monotone_nat_of_le_succ
  intro j
  rw [D.next]
  omega

theorem Ladder.degree_lower (D : Ladder B T s) (j : ℕ) : s ≤ D.deg j := by
  have h := D.degree_mono (Nat.zero_le j)
  rw [D.start] at h
  omega

theorem shiftCost_one (r : ℕ) (T : ℝ) (k : ℕ) : 1 ≤ shiftCost r T k :=
  Nat.succ_le_of_lt (by unfold shiftCost; positivity)

theorem shiftCost_mono (r : ℕ) {T T' : ℝ} {k k' : ℕ} (ht : 1 ≤ T)
    (hu : T ≤ T') (hk : k ≤ k') : shiftCost r T k ≤ shiftCost r T' k' := by
  have ht' := ht.trans hu
  unfold shiftCost
  gcongr
  norm_num

theorem Stage.Room.mono {a : 𝓞 K} {T T' : ℝ} {k k' : ℕ}
    (h : A.Room a T' k') (ht : 1 ≤ T) (hu : T ≤ T') (hk : k ≤ k') :
    A.Room a T k := by
  have ht' := ht.trans hu
  have hb := A.law.pos
  have he : T*2^k ≤ T'*2^k' := by gcongr; norm_num
  have hp : A.price T k ≤ A.price T' k' := by unfold price; gcongr
  unfold Room gridWidth at h ⊢
  refine le_trans ?_ h
  gcongr

end SarnakK.SimLift
