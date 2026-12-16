module

public import SarnakK.RealizeKInverse
public import SarnakK.RealizeKOrbit

/-!
# Translation to the positive interval

The origin and all its neighbours are translated at once. This
preserves the cube filter, including its degenerate cubes, and
hence its exact normalization. Translation commutes with the
successive differences of a group-valued sequence.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open Malcev PrimeTransfer
open scoped Classical BigOperators

variable {N r s D : ℕ}

def positiveInterval (N : ℕ) := Finset.Icc (1:ℤ) (N:ℤ)

theorem mem_shift (x : ℤ) : x ∈ intSegment N ↔ x+1 ∈ positiveInterval N := by
  simp only [intSegment,positiveInterval,Finset.mem_Ico,Finset.mem_Icc]
  omega

def shift (N : ℕ) : ↥(intSegment N) ≃ ↥(positiveInterval N) where
  toFun x := ⟨x.val+1,(mem_shift _).mp x.property⟩
  invFun x := ⟨x.val-1,(mem_shift _).mpr (by simp)⟩
  left_inv x := Subtype.ext (add_sub_cancel_right x.val _)
  right_inv x := Subtype.ext (sub_add_cancel x.val _)

def shiftCube (N k : ℕ) :=
  Equiv.prodCongr (shift N) (Equiv.arrowCongr (Equiv.refl (Fin k)) (shift N))

theorem vertex_shift (k : ℕ) (p : ↥(intSegment N) × (Fin k → ↥(intSegment N)))
    (ω : Finset (Fin k)) :
    cubeVertex (positiveInterval N) k (shiftCube N k p) ω =
      cubeVertex (intSegment N) k p ω + 1 := by
  change (p.1.val+1) + ∑ j ∈ ω, ((p.2 j).val+1-(p.1.val+1)) =
    p.1.val + (∑ j ∈ ω, ((p.2 j).val-p.1.val)) + 1
  simp only [add_sub_add_right_eq_sub]
  abel

theorem cubes_shift (k : ℕ) (p : ↥(intSegment N) × (Fin k → ↥(intSegment N))) :
    p ∈ cubesIn (intSegment N) k ↔ shiftCube N k p ∈ cubesIn (positiveInterval N) k := by
  simp only [cubesIn,Finset.mem_filter,Finset.mem_univ,true_and,vertex_shift,← mem_shift]

theorem uniformity_shift (N k : ℕ) (f : ℤ → ℝ) :
    boxUniformity (intSegment N) k f =
      boxUniformity (positiveInterval N) k (fun n => f (n-1)) := by
  unfold boxUniformity
  rw [Finset.card_equiv (shiftCube N k) (cubes_shift k)]
  congr 2
  exact Finset.sum_equiv (shiftCube N k) (cubes_shift k)
    (fun p _ => Finset.prod_congr rfl (fun ω _ => by simp only [vertex_shift,add_sub_cancel_right]))

theorem mean_shift (N : ℕ) (f : ℤ → ℝ) (w : ℤ → ℂ) :
    (𝔼 n ∈ intSegment N, (f n:ℂ) * w (n+1)) =
      𝔼 n ∈ positiveInterval N, (f (n-1):ℂ) * w n :=
  Finset.expect_equiv (Equiv.addRight (1:ℤ)) mem_shift (fun _ _ => by simp)

namespace Table

variable {T : Table r s D} {g : ℤ → T.G}

theorem diff_shift (g : ℤ → T.G) (k : ℕ) (a : ℤ) :
    (diff (T := T))^[k] (fun n => g (n+a)) = fun n => (diff (T := T))^[k] g (n+a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    funext n
    simp only [diff,add_right_comm n 1 a]

theorem Adapted.shift (h : T.Adapted g) (a : ℤ) : T.Adapted (fun n => g (n+a)) := by
  intro k hk
  rw [diff_shift]
  exact fun i hi n => h k hk i hi (n+a)

end Table
end SarnakK.Hecke.CoordinateInverse
