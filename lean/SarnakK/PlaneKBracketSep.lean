module

public import SarnakK.PlaneKSandersDoubles
public import SarnakK.PlaneKLatticeAngle

/-!
# Separating tests on an additive target

The target need not be finite. One character distinguishing each
nonzero point suffices, since repeated doubling magnifies a small arc.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

abbrev U := Additive Circle
abbrev Test (F : Type) [AddCommGroup F] := F →+ U

def val (x : U) : ℂ := x.toMul

theorem val_zero : val 0 = 1 := rfl

theorem val_add (x y : U) : val (x+y) = val x * val y := rfl

theorem val_norm (x : U) : ‖val x‖ = 1 := Circle.norm_coe _

theorem val_injective : Function.Injective val :=
  fun _ _ he => congrArg Additive.ofMul (Subtype.ext he)

theorem val_dist (x y : U) : ‖val (x+y) - val y‖ = ‖val x - 1‖ := by
  rw [val_add,← sub_one_mul,norm_mul,val_norm,mul_one]

def Separates (F : Type) [AddCommGroup F] : Prop := ∀ x : F, x ≠ 0 → ∃ χ : Test F, χ x ≠ 0

theorem vector_separates (d : ℕ) : Separates (Fin d → U) := by
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact ⟨⟨⟨fun y => y i,rfl⟩,fun _ _ => rfl⟩,hi⟩

theorem double_away {x : U} (hx : x ≠ 0) : ∃ n : ℕ, 1/4 < ‖val ((2^n:ℕ) • x)-1‖ := by
  have h₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (show val x ≠ 1 from
    fun h => hx (val_injective (h.trans val_zero.symm))))
  by_contra! h
  have hi (n : ℕ) : (3/2:ℝ)^n*‖val x-1‖ ≤ ‖val ((2^n:ℕ) • x)-1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_assoc,mul_smul,two_smul,val_add]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (Sanders.double_gain (h n))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((1/4:ℝ)/‖val x-1‖)
    (by norm_num : (1:ℝ) < 3/2)
  exact ((div_lt_iff₀ h₀).mp hn).not_ge ((hi n).trans (h n))

theorem Separates.far (hs : Separates F) {x : F} (hx : x ≠ 0) :
    ∃ χ : Test F, 1/4 < ‖val (χ x)-1‖ := by
  obtain ⟨χ,hχ⟩ := hs x hx
  obtain ⟨n,hn⟩ := double_away hχ
  exact ⟨(2^n:ℕ) • χ,by rw [AddMonoidHom.smul_apply]; exact hn⟩

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
