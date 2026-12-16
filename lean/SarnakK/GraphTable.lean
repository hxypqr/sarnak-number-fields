module

public import SarnakK.GraphHeight

/-!
# A polynomial-size table of possible graph matrices
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.GraphLie
open Finset LieModule LieAlgebra PrimeTransfer.MarkWave.Lifting
open scoped Classical BigOperators

open Matrix ColourMatrix
variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ℕ}

abbrev Entry (D : ℕ) := Fin (2*D+1)
abbrev GraphCode (ι : Type) (D : ℕ) := Entry D × (ι → ι → Entry D)

def entry (x : Entry D) : ℤ := (x.val:ℤ) - D

def encode (z : ℤ) (hz : z.natAbs ≤ D) : Entry D := ⟨(z+(D:ℤ)).toNat,by omega⟩

@[simp] theorem read_encode (z : ℤ) (hz : z.natAbs ≤ D) : entry (encode z hz) = z := by
  unfold entry encode
  simp only
  omega

def decode (c : GraphCode ι D) : Matrix ι ι ℚ :=
  Matrix.of fun i j => (entry (c.2 i j):ℚ) / (entry c.1:ℚ)

theorem HasHeight.code {M : Matrix ι ι ℚ} (h : HasHeight M D) :
    ∃ c : GraphCode ι D, decode c = M := by
  obtain ⟨q,hq,hD,A,hA,he⟩ := h
  refine ⟨⟨encode q hD,fun i j => encode (A i j) (hA i j)⟩,?_⟩
  ext i j
  have hh : (q:ℚ) * M i j = (A i j:ℚ) := congrArg (fun X => X i j) he
  simp only [decode,Matrix.of_apply,read_encode]
  rw [div_eq_iff (by exact_mod_cast hq),mul_comm,hh]

theorem graph_code_count (ι : Type) [Fintype ι] (D : ℕ) :
    Fintype.card (GraphCode ι D) = (2*D+1)^(1+Fintype.card ι * Fintype.card ι) := by
  simp only [GraphCode,Entry,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    pow_add,pow_one,pow_mul]

end SarnakK.GraphLie
