module

public import SarnakK.PlaneKBracketSep

/-!
# A separating family obtained by independent binary choices

For a fixed obstruction, toggling its own bit moves the evaluation
by more than one quarter. At most one of a paired set of samples can
therefore land inside the small arc around one.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]

def flip (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun b j := if j = i then !(b j) else b j
  invFun b j := if j = i then !(b j) else b j
  left_inv b := funext fun j => by by_cases h : j = i <;> simp [h]
  right_inv b := funext fun j => by by_cases h : j = i <;> simp [h]

def selector (θ : I → Test F) (b : I → Bool) : Test F := ∑ i, if b i then θ i else 0

def near (χ : Test F) (x : F) : Prop := ‖val (χ x)-1‖ ≤ 1/16

theorem near_not_both {χ : Test F} {x : F} (hχ : 1/4 < ‖val (χ x)-1‖) (η : Test F) :
    near (χ+η) x → ¬ near η x := by
  intro ha hb
  have hh := norm_sub_le_norm_sub_add_norm_sub (val (χ x+η x)) 1 (val (η x))
  rw [val_dist,norm_sub_rev 1] at hh
  unfold near at ha hb
  rw [AddMonoidHom.add_apply] at ha
  linarith

theorem flip_score (θ : I → Test F) (i : I) {x : F} (h : 1/4 < ‖val (θ i x)-1‖)
    (b : I → Bool) :
    (if near (selector θ b) x then 1 else 0) +
      (if near (selector θ (flip i b)) x then 1 else 0) ≤ (1:ℕ) := by
  let R := ∑ j ∈ Finset.univ.erase i, if b j then θ j else 0
  have he : selector θ b = (if b i then θ i else 0) + R :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have he' : selector θ (flip i b) = (if b i then 0 else θ i) + R := by
    rw [selector,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine congrArg₂ (·+·) ?_ ?_
    · cases hi : b i <;> simp [flip,hi]
    exact Finset.sum_congr rfl fun j hj => by
      simp [flip,(Finset.mem_erase.mp hj).1]
  have h' : ¬ (near (selector θ b) x ∧ near (selector θ (flip i b)) x) := by
    rw [he,he']
    cases hi : b i <;> simp only [Bool.false_eq_true,ite_false,ite_true,zero_add]
    · exact fun hn => near_not_both h R hn.2 hn.1
    exact fun hn => near_not_both h R hn.1 hn.2
  split_ifs <;> first | omega | tauto

theorem near_count (θ : I → Test F) (i : I) {x : F} (h : 1/4 < ‖val (θ i x)-1‖) :
    2 * (∑ b : I → Bool, if near (selector θ b) x then 1 else 0) ≤ Fintype.card (I → Bool) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun b _ => flip_score θ i h b
  rw [Finset.sum_add_distrib,Equiv.sum_comp (flip i) (fun b =>
    if near (selector θ b) x then (1:ℕ) else 0),← two_mul] at hh
  simpa using hh

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
