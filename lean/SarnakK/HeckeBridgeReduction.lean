module

public import SarnakK.HeckeBridgeCompose

/-!
# Reduction of a whole polynomial orbit in Mal'cev coordinates

At each step subtract the floors of the coefficients in a single coordinate.
The resulting integer correction varies with the lattice point. The next
family of terms is chosen before the coefficients, so the final unit ball
is independent of the orbit and of the size of its coefficients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {e : Coordinates K} {r : ℕ}

def Terms.vector (P : Terms e) (a : Fin r → P.index → ℝ) (x : 𝓞 K) : Space r :=
  fun i => P.eval (a i) x

namespace Chart

variable (A : Chart r) (P : Terms e)

theorem reduced_before (n : ℕ) (hn : n ≤ r) :
    ∃ Q : Terms e, ∀ x : 𝓞 K → Space r, InTerms P x →
      ∃ y, InTerms Q y ∧ ReducedBefore Q n y ∧
        ∀ {L F}, A.Observable L F → ∀ v, F (y v) = F (x v) := by
  induction n with
  | zero => exact ⟨P,fun x hx => ⟨x,hx,fun _ hi => (Nat.not_lt_zero _ hi).elim,
      fun _ _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨Q,hQ⟩ := ih (Nat.le_of_succ_le hn)
    let i : Fin r := ⟨n,hn⟩
    obtain ⟨R,hR⟩ := A.shift_terms Q i
    refine ⟨Q.join R,?_⟩
    intro x hx
    obtain ⟨y,hy,hb,he⟩ := hQ x hx
    obtain ⟨m,hm,hr⟩ := (hy i).reduce
    refine ⟨fun v => A.shift i (y v) (m v),fun j => (hR y hy m hm j).right Q,?_,
      fun hF v => (hF.period i (y v) (m v)).trans (he hF v)⟩
    intro j hj
    unfold shift
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|heq
    · simp only [A.earlier i j hlt]
      exact (hb j hlt).left R
    have hji : j = i := Fin.ext heq
    simp only [hji,A.diagonal]
    exact hr.left R

theorem reduce_terms :
    ∃ Q : Terms e, ∀ x : 𝓞 K → Space r, InTerms P x →
      ∃ a : Fin r → Q.index → ℝ, ‖a‖ ≤ 1 ∧
        ∀ {L F}, A.Observable L F → ∀ v, F (Q.vector a v) = F (x v) := by
  obtain ⟨Q,hQ⟩ := A.reduced_before P r le_rfl
  refine ⟨Q,?_⟩
  intro x hx
  obtain ⟨y,_,hy,he⟩ := hQ x hx
  choose a ha heq using fun i : Fin r => hy i i.isLt
  refine ⟨a,(pi_norm_le_iff_of_nonneg zero_le_one).mpr ha,?_⟩
  have hya : y = Q.vector a := by
    funext v i
    exact congrFun (heq i) v
  rwa [← hya]

end Chart
end SarnakK.Malcev
