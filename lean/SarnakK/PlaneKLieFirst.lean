module

public import SarnakK.PlaneKLieBound

/-!
# The cost of first-kind multiplication
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}

def Word.cost : Word → ℕ
  | .x | .y => 0
  | .comm a b => a.cost + b.cost + 5

def Series.cost : Series → ℕ
  | .zero => 0
  | .more _ a b t => a.cost + b.cost + t.cost + 8

def Series.Admissible (T : Series) (D : ℕ) : Prop := T.height ≤ D ∧ T.height.factorial ∣ D

variable [Fintype σ] {B : StructureConstants r s M} {w : σ → ℕ}
    {x y : Fin r → MvPolynomial σ ℚ} (hD : Controls B D w)
    (hx : Family B D n w x) (hy : Family B D n w y)

include hD hx hy

theorem Word.bound (a : Word) :
    Family B D (n+a.cost) w (a.run B x y) := by
  have hd := one_le_two.trans hD.two
  induction a with
  | x => exact hx
  | y => exact hy
  | comm a b ha hb =>
    rw [run,cost]
    exact ((ha.mono hd (show n+a.cost ≤ n+a.cost+b.cost by omega)).comm
      (hb.mono hd (by omega)) hD).mono hd (by omega)

theorem Series.bound {T : Series} (ht : T.Admissible D) :
    Family B D (n+T.cost) w (T.run B x y) := by
  have hd := one_le_two.trans hD.two
  induction T with
  | zero => exact Family.zero
  | more q a b t ih =>
    obtain ⟨ht,hdv⟩ := ht
    rw [Series.height] at ht hdv
    have hq : q.den ∣ D := (Nat.dvd_factorial q.den_pos (by omega)).trans hdv
    have hh := ih ⟨by omega,(Nat.factorial_dvd_factorial (by omega)).trans hdv⟩
    have h₀ := ((Word.comm a b).bound hD hx hy).scale hD hq (by omega)
    rw [Word.cost,Word.run] at h₀
    rw [Series.cost,Series.run]
    let k := n+a.cost+b.cost+t.cost+7
    exact ((h₀.mono hd (show _ ≤ k by unfold k; omega)).add
      (hh.mono hd (by unfold k; omega)) hD.two).mono hd (by unfold k; omega)

theorem bch_bound {T : Series} (ht : T.Admissible D) :
    Family B D (n+T.cost+2) w (bch T B x y) := by
  have hd := one_le_two.trans hD.two
  exact ((hx.add hy hD.two).mono hd (show n+1 ≤ n+T.cost+1 by omega)).add
    ((T.bound hD hx hy ht).mono hd (by omega)) hD.two

end SarnakK.Hecke.CoordinateInverse.Lie
