module

public import SarnakK.HeckeBridgeLogTriangular
public import SarnakK.HeckeBridgeFlagProjection

/-!
# The logarithm is invertible by successive weight corrections
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X₀" => F.space.coord

open PowerGrid MvPolynomial
variable {b j l : ℕ} {x y z a : G}

namespace Arithmetic

theorem agree_log (h : F.Arithmetic) (hx : F.Agree j x y) :
    ∀ i, F.space.degree i < j → F.logarithm x i = F.logarithm y i := by
  intro i hi
  apply sub_eq_zero.mp
  rw [h.log_change hx hi.le,hx i hi,sub_self]

theorem agree_of_log (h : F.Arithmetic)
    (hx : ∀ i, F.space.degree i < j → F.logarithm x i = F.logarithm y i) :
    F.Agree j x y := by
  induction j with
  | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ j ih =>
    have ha := ih (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    intro i hi
    apply sub_eq_zero.mp
    rw [← h.log_change ha (Nat.le_of_lt_succ hi),hx i hi,sub_self]

theorem log_injective (h : F.Arithmetic) : Function.Injective F.logarithm := by
  intro x y he
  apply F.space.coord.injective
  exact funext fun i => h.agree_of_log (j := s+1)
    (fun l _ => congrFun he l) i (Nat.lt_succ_of_le (F.degree_le i))

end Arithmetic

def correct (F : Flag e S d k s) (v : F.space.I → ℝ) (x : G) : G :=
  F.space.coord.symm (F.space.coord x + (v - F.logarithm x))

def approximate (F : Flag e S d k s) (v : F.space.I → ℝ) : ℕ → G
  | 0 => F.space.coord.symm v
  | n+1 => F.correct v (F.approximate v n)

theorem correct_coord (F : Flag e S d k s) (v : F.space.I → ℝ) (x : G) (i : F.space.I) :
    F.space.coord (F.correct v x) i = F.space.coord x i + (v i - F.logarithm x i) := by
  rw [correct,Equiv.apply_symm_apply,Pi.add_apply,Pi.sub_apply]

namespace Arithmetic

theorem approximate_ok (h : F.Arithmetic) (v : F.space.I → ℝ) (n : ℕ) :
    ∀ i, F.space.degree i ≤ n → F.logarithm (F.approximate v n) i = v i := by
  induction n with
  | zero => exact fun i hi => ((h.degree_pos i).not_ge hi).elim
  | succ n ih =>
    let x := F.approximate v n
    have ha : F.Agree (n+1) (F.correct v x) x := by
      intro i hi
      rw [F.correct_coord,show F.logarithm x i = v i from ih i (Nat.le_of_lt_succ hi),
        sub_self,add_zero]
    intro i hi
    change F.logarithm (F.correct v x) i = v i
    have he := h.log_change ha hi
    rw [F.correct_coord] at he
    linarith

theorem log_surjective (h : F.Arithmetic) : Function.Surjective F.logarithm :=
  fun v => ⟨F.approximate v s,funext fun i => h.approximate_ok v s i (F.degree_le i)⟩

def logEquiv (h : F.Arithmetic) : G ≃ (F.space.I → ℝ) where
  toFun := F.logarithm
  invFun v := F.approximate v s
  left_inv _ := h.log_injective (funext fun i => h.approximate_ok _ s i (F.degree_le i))
  right_inv _ := funext fun i => h.approximate_ok _ s i (F.degree_le i)

end Arithmetic

def principal (F : Flag e S d k s) (x : G) := (F.coord x).1

def principalLog (F : Flag e S d k s) (x : G) (i : F.I) := F.logarithm x (.inl i)

theorem principal_log (h : S.φ x = S.φ y) (F : Flag e S d k s) :
    F.principalLog x = F.principalLog y := by
  have he (n : ℕ) : F.principal (x^n) = F.principal (y^n) :=
    (F.projection _ _).mp (by rw [map_pow,map_pow,h])
  funext i
  unfold principalLog logarithm blend
  exact Finset.sum_congr rfl fun j _ => congrArg (fun z => z * _) (congrFun (he (j+1)) i)

theorem Arithmetic.log_base_change (h : F.Arithmetic)
    (hx : ∀ i, F.baseWeight i < j → F.principal x i = F.principal y i)
    {i : F.I} (hi : F.baseWeight i ≤ j) :
    F.principalLog x i - F.principalLog y i = F.principal x i - F.principal y i := by
  have ha : F.Agree j (F.sectionAt x) (F.sectionAt y) := by
    rintro (l|l) hl
    · change (F.coord (F.sectionAt x)).1 l = (F.coord (F.sectionAt y)).1 l
      rw [F.sectionAt_coord,F.sectionAt_coord]
      exact hx l hl
    change (F.coord (F.sectionAt x)).2 l = (F.coord (F.sectionAt y)).2 l
    rw [F.sectionAt_coord,F.sectionAt_coord]
  have he := h.log_change (i := .inl i) ha hi
  change F.principalLog _ i - F.principalLog _ i =
    (F.coord (F.sectionAt x)).1 i - (F.coord (F.sectionAt y)).1 i at he
  rw [principal_log (F.sectionAt_projection x) F,principal_log (F.sectionAt_projection y) F,
    F.sectionAt_coord,F.sectionAt_coord] at he
  exact he

theorem Arithmetic.log_base (h : F.Arithmetic) (hx : F.principalLog x = F.principalLog y) :
    S.φ x = S.φ y := by
  have ha (j) : ∀ i, F.baseWeight i < j → F.principal x i = F.principal y i := by
    induction j with
    | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
    | succ j ih =>
      intro i hi
      apply sub_eq_zero.mp
      rw [← h.log_base_change ih (Nat.le_of_lt_succ hi),hx,sub_self]
  exact (F.projection _ _).mpr (funext fun i => ha (s+1) i (Nat.lt_succ_of_le (F.base_bound i)))

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
