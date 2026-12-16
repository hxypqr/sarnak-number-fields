module

public import SarnakK.KaiKStripLine

/-!
# Boundedly many exits from each affine cell along every line
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "R" => 𝓞 K

variable {I T : Ideal (𝓞 K)} {a : 𝓞 K} {L : ℝ}

local notation "dK" => Module.finrank ℚ K

open Polynomial

theorem departures_all {n b : ℕ} (f : Fin n → ℕ → Prop)
    (h : ∀ k, Departures (f k) b) :
    Departures (fun i => ∀ k, f k i) (n*b) := by
  unfold Departures at h
  choose S hs hk using h
  refine ⟨Finset.univ.biUnion S, Finset.card_biUnion_le.trans ?_,?_⟩
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => hs k)
  intro i hi hj
  obtain ⟨k,hk'⟩ := not_forall.mp hj
  exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hk k i (hi k) hk'⟩

theorem departures_coordinate (x t : ℤ) (q : ℕ) :
    Departures (fun i : ℕ => (x + i • t).natAbs ≤ q) 2 := by
  let p : ℝ[X] := C (x:ℝ) + X*C (t:ℝ)
  have hp : p.natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_mul_C_le ..).trans (by simp)))
  refine departures_poly (C (((q+1:ℕ):ℝ)^2) - p^2) ?_ ?_
  · exact (natDegree_sub_le ..).trans (max_le (by simp) (natDegree_pow_le.trans
      (show 2*p.natDegree ≤ 2 by omega)))
  intro i
  rw [eval_sub,eval_C,eval_pow,sub_pos,sq_lt_sq,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (q+1))]
  have he : |p.eval (i:ℝ)| = ((x + i • t).natAbs:ℝ) := by
    conv_rhs => rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    simp [p]
  rw [he,Nat.cast_lt]
  omega

theorem departures_box (e : Coordinates K) (H : ℝ) (x t : R) :
    Departures (fun i : ℕ => x + i • t ∈ centredBox e H) (dK*2) := by
  simp only [mem_centredBox,map_add,Pi.add_apply,map_nsmul,Pi.smul_apply]
  exact departures_all (fun k i => (e x k + i • e t k).natAbs ≤ ⌊H⌋₊)
    (fun k => departures_coordinate ..)

theorem departures_stripCell (e : Coordinates K) (N : ℕ) (a b : R) (T : IdlK) (j : ℕ)
    (H : ℝ) (r x t : R) :
    Departures (fun i : ℕ => x + i • t ∈ stripCell e N a b T j H r) (10*dK) := by
  have h := (departures_box e (H+1) x t).and
    ((departures_box e H (r + (T.absNorm:R)*x) ((T.absNorm:R)*t)).and
      ((departures_norm (r + (T.absNorm:R)*x) ((T.absNorm:R)*t) T.absNorm
        ((Ideal.span {(T.absNorm:R)}).absNorm*j)).and
        ((departures_box e N (quot T.absNorm (a*r) + a*x) (a*t)).and
          (departures_box e N (quot T.absNorm (b*r) + b*x) (b*t)))))
  rw [show 10*dK = dK*2+(dK*2+(2*dK+(dK*2+dK*2))) by omega]
  simpa only [stripCell,Finset.mem_filter,mul_add,mul_smul_comm,← add_assoc] using h

end SarnakK.PrimeClasses.Kai.Vaughan
