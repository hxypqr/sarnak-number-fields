module

public import SarnakK.RealizeKPeriodicRound

/-!
# Chart waves on finite additive groups

The tent truncation removes the ambiguity of the logarithm at the
cut. Whenever a short translation sees a nonzero value at either
endpoint, the centered logarithms add without an integer carry.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}
  {χ : Fin r → AddChar G ℂ} {ρ : ℝ}
variable {Q : Form r} {t x : G} {v w : V r}


structure Wave (G : Type) [AddCommGroup G] (r : ℕ) where
  χ : Fin r → AddChar G ℂ
  Q : Form r
  origin : G
  twist : AddChar G ℂ

def core (Q : Form r) (v : V r) := Torus.phase (Q v v) * tent (1/4) v

def Wave.value (W : Wave G r) (x : G) : ℂ :=
  core W.Q (logs W.χ (x-W.origin)) * W.twist (x-W.origin)

theorem Wave.bound (W : Wave G r) (x : G) : ‖W.value x‖ ≤ 1 := by
  rw [Wave.value,core,norm_mul,AddChar.norm_apply,mul_one,norm_mul,Torus.phase_norm,one_mul]
  exact tent_norm (by norm_num) _

theorem logs_half (χ : Fin r → AddChar G ℂ) (x : G) : ‖logs χ x‖ ≤ 1/2 := by
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i =>
    (Real.norm_eq_abs _).le.trans (angle_bound ..)

theorem core_agree (Q : Form r) (hv : ‖v‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2)
    (he : ∀ i, Torus.phase (v i) = Torus.phase (w i)) : core Q v = core Q w := by
  by_cases h₁ : ‖v‖ ≤ 1/4
  · have h : w=v := funext fun i => phase_injective (he i).symm
      ((coord_le _ _).trans hw) ((coord_le _ _).trans h₁)
    rw [h]
  by_cases h₂ : ‖w‖ ≤ 1/4
  · have h : v=w := funext fun i => phase_injective (he i)
      ((coord_le _ _).trans hv) ((coord_le _ _).trans h₂)
    rw [h]
  simp only [core,mul_zero,tent_support (by norm_num : (0:ℝ)<1/4) _ (lt_of_not_ge h₁).le,
    tent_support (by norm_num : (0:ℝ)<1/4) _ (lt_of_not_ge h₂).le]

theorem logs_translate {u : V r} (hv : ‖v‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2)
    (hu : ‖u‖ ≤ 1/8) (he : ∀ i, Torus.phase (w i) = Torus.phase (v i + u i))
    (hs : ‖v‖ ≤ 1/4 ∨ ‖w‖ ≤ 1/4) : w = v+u := by
  ext i
  obtain ⟨k,hk⟩ := phase_equal (he i)
  have ha := abs_le.mp ((coord_le _ i).trans hv)
  have hb := abs_le.mp ((coord_le _ i).trans hw)
  have hc := abs_le.mp ((coord_le _ i).trans hu)
  have h : |(k:ℝ)| < 1 := by
    rw [abs_lt]
    rcases hs with h|h <;>
      have hh := abs_le.mp ((coord_le _ i).trans h) <;>
      constructor <;> linarith
  have hk' : |k| < (1:ℤ) := by exact_mod_cast h
  have hk₀ : k = 0 := by rw [abs_lt] at hk'; omega
  simpa [hk₀] using hk

variable {S : Finset (AddChar G ℂ)}

def chartChar (C : Chart S r) (i : Fin r) : AddChar G ℂ where
  toFun x := Torus.phase (C.log x i)
  map_zero_eq_one' := by
    obtain ⟨k,hk⟩ := C.carry 0 0 i
    have h : C.log 0 i = ((-k:ℤ):ℝ) := by rw [Int.cast_neg]; rw [zero_add] at hk; linarith
    rw [h]
    simpa [Torus.phase] using Torus.phase_periodic 0 (-k)
  map_add_eq_mul' x y := by
    obtain ⟨k,hk⟩ := C.carry x y i
    rw [hk,Torus.phase_periodic,Torus.phase_add]

theorem chart_word (C : Chart S r) (Q : Form r) (y : G) (ψ : AddChar G ℂ)
    {f : G → ℂ} {δ : ℝ}
    (h : δ ≤ ‖coefficient (fun t => f (y+t) * Torus.phase (Q (C.log t) (C.log t)) *
      tent (1/4) (C.log t)) ψ‖) :
    ∃ W : Wave G r, δ ≤ ‖𝔼 x, f x * W.value x‖ := by
  let W : Wave G r := ⟨chartChar C,Q,y,ψ⟩
  have he (x : G) : W.value (y+x) = core Q (C.log x) * ψ x := by
    change core Q (logs (chartChar C) (y+x-y)) * ψ (y+x-y) = _
    rw [add_sub_cancel_left]
    congr 1
    refine core_agree Q (logs_half ..) ?_ (fun i => angle_phase (chartChar C i) x)
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i =>
      (Real.norm_eq_abs _).le.trans (C.half _ _)
  refine ⟨W,?_⟩
  apply le_of_le_of_eq h
  congr 1
  refine Fintype.expect_equiv (Equiv.addLeft y) _ _ fun x => ?_
  rw [Equiv.coe_addLeft,he,core]
  ring

end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
