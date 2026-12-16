module

public import SarnakK.CornerRound
public import SarnakK.MarkWaveLattice

/-!
# Polynomial trajectories on arbitrary Boolean faces
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open Finset NumberField DifferenceLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {r d n k : ℕ} {e : Coordinates K}

omit [NumberField K] in
@[simp] theorem faceSum_bottom (t : List (𝓞 K)) :
    faceSum (bottomBit n) t = 0 := by
  induction n generalizing t with
  | zero => simp [faceSum]
  | succ n ih =>
    rw [faceSum]
    change (if false then _ else _) + faceSum (bottomBit n) t.tail = (0:𝓞 K)
    simp [ih]

theorem coord_order (e : Coordinates K) (x : 𝓞 K) (t : List (𝓞 K)) (i : Fin dK) (n : ℕ) :
    BitOrder (n := n) 2 (fun b => (e (x + faceSum b t) i:ℝ)) := by
  induction n generalizing x t with
  | zero => simp [BitOrder]
  | succ n ih =>
    rw [BitOrder]
    constructor
    · intro a
      simpa only [faceSum,attach_zero,attach_succ,← add_assoc] using
        ih (x + if a then t.headD 0 else 0) t.tail
    have he : bitDiff (n := n) (fun b => (e (x + faceSum b t) i:ℝ)) =
        fun _ => (e (t.headD 0) i:ℝ) := by
      funext b
      simp [bitDiff,faceSum,map_add]
    rw [he]
    exact BitOrder.const _ _

theorem monomial_order (e : Coordinates K) (x : 𝓞 K) (t : List (𝓞 K))
    (n d : ℕ) (i : (Terms.monomials e d).index) :
    BitOrder (n := n) (1+2*d) (fun b =>
      ((Terms.monomials e d).value i (x + faceSum b t):ℝ)) := by
  induction d with
  | zero =>
    simpa [Terms.monomials,Terms.powers,Terms.constant] using BitOrder.const n 1
  | succ d ih =>
    obtain ⟨j,k⟩ := i
    have hk : BitOrder (n := n) 2 (fun b =>
        ((Terms.affineTerms e).value k (x+faceSum b t):ℝ)) := by
      rcases k with _|a
      · simpa [Terms.affineTerms] using (BitOrder.const n 1).raise (show 1 ≤ 2 by decide)
      exact coord_order e x t a n
    rw [show 1+2*(d+1) = 1+2*d+2 by omega]
    simpa only [Terms.monomials,Terms.powers,Terms.product,Int.cast_mul] using (ih j).mul hk

theorem BitOrder.sum {I : Type} (D : Finset I) (f : I → Bits n → ℝ)
    (hf : ∀ i, BitOrder k (f i)) :
    BitOrder k (fun b => ∑ i ∈ D, f i b) := by
  induction D using Finset.induction_on with
  | empty => simpa using BitOrder.zero n k
  | @insert i D hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem LatticeTrajectory.bitOrder {X : 𝓞 K → Space r} (hX : LatticeTrajectory e d X)
    (x : 𝓞 K) (t : List (𝓞 K)) (n : ℕ) (i : Fin r) :
    BitOrder (n := n) (1+(1+2*d)) (fun b => X (x+faceSum b t) i) := by
  obtain ⟨a,ha⟩ := hX i
  have h (b : Bits n) : X (x+faceSum b t) i = (Terms.monomials e d).eval a
      (x+faceSum b t) := congrFun ha _
  simp only [h,Terms.eval]
  exact BitOrder.sum _ (fun j b => a j * ((Terms.monomials e d).value j
    (x+faceSum b t):ℝ)) (fun j => (BitOrder.const n (a j)).mul (monomial_order e x t n d j))

end SarnakK.Malcev
