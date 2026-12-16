module

public import SarnakK.PlaneKSunRows

/-!
# A finite list of possible systems and integer carries
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
namespace Sun

variable {G : Type} [AddCommGroup G] [Fintype G] {k d n : ℕ}
variable {χ : G → Fin d → AddChar G ℂ} {Ω : Form d} {z : G} {t : Tuple G}
  {u : System d} {c : Fin (4*d) → ℤ}

abbrev Word (k : ℕ) := ↥(Finset.Icc (-(2^k:ℤ)) (2^k:ℤ))

abbrev Code (d k : ℕ) :=
  (Fin (4*d) → Four (Fin d → Word k)) × (Fin (4*d) → Word (d+k+2))

def rowPart (w : Code d k) : System d :=
  fun i => (((fun j => ((w.1 i).1.1 j).val),(fun j => ((w.1 i).1.2 j).val)),
    (fun j => ((w.1 i).2.1 j).val),(fun j => ((w.1 i).2.2 j).val))

def intPart (w : Code d k) : Fin (4*d) → ℤ := fun i => (w.2 i).val

theorem word_card (k : ℕ) : Fintype.card (Word k) ≤ 2^(k+2) := by
  change Fintype.card ↥(Finset.Icc (-(2^k:ℤ)) (2^k:ℤ)) ≤ _
  rw [Fintype.card_coe,Int.card_Icc]
  conv_rhs => rw [pow_add]
  have h : (0:ℤ) < 2^k := by positivity
  have h' : (↑(2^k:ℕ):ℤ) = (2:ℤ)^k := by push_cast; rfl
  omega

def colorCost (d k : ℕ) := ((k+2)*d*4 + (d+k+4))*(4*d)

theorem code_card (d k : ℕ) : Fintype.card (Code d k) ≤ 2^colorCost d k := by
  simp only [Code,Four,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
  conv_rhs => rw [colorCost,pow_mul,pow_add,mul_pow,show d+k+4=d+k+2+2 by omega]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _) (Nat.pow_le_pow_left (word_card _) _)
  conv_rhs => rw [pow_mul,pow_mul,show (4:ℕ) = 2+2 from rfl,pow_add,sq]
  have h := Nat.pow_le_pow_left (word_card k) d
  exact Nat.mul_le_mul (Nat.mul_le_mul h h) (Nat.mul_le_mul h h)

def word (k : ℕ) (z : ℤ) (h : |(z:ℝ)| ≤ 2^k) : Word k :=
  ⟨z,Finset.mem_Icc.mpr (abs_le.mp (show |z| ≤ (2:ℤ)^k by exact_mod_cast h))⟩

theorem carry_bound (h : compatible χ t k u) (hc : carry χ z t u c) (i : Fin (4*d)) :
    |(c i:ℝ)| ≤ 2^(d+k+2) := by
  obtain ⟨ha,hb,hd,he⟩ := h.1 i
  rw [← hc i]
  change |pairInt (logs (χ t.1) z) (u i).1.1 + pairInt (logs (χ t.2.1) z) (u i).1.2 +
    (pairInt (logs (χ t.2.2.1) z) (u i).2.1 + pairInt (logs (χ t.2.2.2) z) (u i).2.2)| ≤ _
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) (abs_add_le ..)).trans ?_)
  refine (add_le_add (add_le_add (pair_bound ha (χ t.1) z) (pair_bound hb (χ t.2.1) z))
    (add_le_add (pair_bound hd (χ t.2.2.1) z) (pair_bound he (χ t.2.2.2) z))).trans ?_
  have hh : (d:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  rw [pow_add,pow_add]
  linarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^k)]

theorem choose_code (χ : G → Fin d → AddChar G ℂ) (z : G) (t : Tuple G) (k : ℕ) :
    ∃ w : Code d k, compatible χ t k (rowPart w) ∧ carry χ z t (rowPart w) (intPart w) := by
  obtain ⟨u,hu⟩ := choose_system χ t k
  obtain ⟨c,hc⟩ := choose_carry hu z
  let w : Code d k :=
    ((fun i => (((fun j => word k _ ((hu.1 i).1 j)),(fun j => word k _ ((hu.1 i).2.1 j))),
      (fun j => word k _ ((hu.1 i).2.2.1 j)),(fun j => word k _ ((hu.1 i).2.2.2 j)))),
      fun i => word _ _ (carry_bound hu hc i))
  exact ⟨w,hu,hc⟩

end Sun
end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
