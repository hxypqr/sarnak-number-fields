module

public import SarnakK.PlaneKBracketPhase
public import SarnakK.PlaneKLatticeChart
public import SarnakK.RealizeKLatticePair

/-!
# Rational bracket coordinates on a cyclic lattice chart

The carry law alone turns each logarithmic coordinate into a genuine
character modulo one. Two sufficiently close centered representatives
therefore have exactly the expected logarithmic difference.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

variable {S : Finset (AddChar (ZMod M) ℂ)} (C : Lattice.Chart S k)

def char (i : Fin k) : ZMod M →+ U :=
  AddMonoidHom.mk' (fun x => phase (C.log x i)) (by
    intro x y
    obtain ⟨z,hz⟩ := C.carry x y i
    rw [hz,map_add,phase_int,add_zero,map_add])

theorem char_cast (i : Fin k) (h : ℤ) :
    phase (C.log (h : ZMod M) i) = phase ((h:ℝ)*C.log 1 i) := by
  change char C i (h:ZMod M) = _
  have hh : (h:ZMod M) = h • (1:ZMod M) := by simp
  rw [hh,map_zsmul,← zsmul_eq_mul, map_zsmul]
  rfl

theorem char_period (i : Fin k) :
    ∃ l : ℤ, (M:ℝ)*C.log 1 i = l := by
  have h := (char_cast C i (M:ℤ)).symm
  rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_self] at h
  have hz : phase (C.log 0 i) = phase 0 := (map_zero (char C i)).trans (map_zero phase).symm
  simpa using phase_eq (h.trans hz)

theorem chart_frequencies [NeZero M] :
    ∃ l : Fin k → ℤ, ∀ h : ℤ, ∀ i,
      phase (coordinates M l h i) = phase (C.log (h:ZMod M) i) := by
  choose l hl using char_period C
  refine ⟨l,fun h i => ?_⟩
  rw [coordinates,bracket_phase,char_cast,← hl]
  congr 1
  rw [div_eq_iff (by exact_mod_cast NeZero.ne M : (M:ℝ) ≠ 0)]
  ring

theorem chart_difference {l : Fin k → ℤ}
    (hl : ∀ h : ℤ, ∀ i, phase (coordinates M l h i) = phase (C.log (h:ZMod M) i))
    (x y : ℤ) (hx : ‖coordinates M l x - coordinates M l y‖ ≤ 1/4) :
    C.log ((x:ZMod M)-y) = coordinates M l x - coordinates M l y := by
  funext i
  have hi := (norm_le_pi_norm (coordinates M l x - coordinates M l y) i).trans hx
  rw [Real.norm_eq_abs] at hi
  refine Lattice.phase_injective (congrArg val (show phase (C.log ((x:ZMod M)-y) i) =
    phase ((coordinates M l x - coordinates M l y) i) from ?_)) (C.half ..) hi
  rw [Pi.sub_apply,map_sub,hl,hl]
  exact map_sub (char C i) _ _

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
