module

public import Mathlib

/-!
# Extension of a unitary character from an arbitrary subgroup

The algebraic step applies before imposing the ray condition and
passing to a continuous character on the idèle class group.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke

@[instance_reducible] private def circleDivisible : DivisibleBy (Additive Circle) ℤ where
  div a n := Additive.ofMul (Circle.exp ((a.toMul : ℂ).arg / (n : ℝ)))
  div_zero a := by
    change Additive.ofMul (Circle.exp ((a.toMul : ℂ).arg / ((0 : ℤ) : ℝ))) = 0
    simp
  div_cancel := by
    intro n a hn
    apply Additive.toMul.injective
    change Circle.exp ((a.toMul : ℂ).arg / (n : ℝ)) ^ n = a.toMul
    rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_comm, div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hn),
      Circle.exp_arg]

private def asAdd {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) :
    Additive A →+ Additive B where
  toFun x := Additive.ofMul (f x.toMul)
  map_zero' := congrArg Additive.ofMul f.map_one
  map_add' x y := congrArg Additive.ofMul (f.map_mul x.toMul y.toMul)

theorem extend_unitary {A G : Type} [CommGroup A] [CommGroup G]
    (i : A →* G) (hi : Function.Injective i) (χ : A →* Circle) :
    ∃ ψ : G →* Circle, ∀ x, ψ (i x) = χ x := by
  let : DivisibleBy (Additive Circle) ℤ := circleDivisible
  have hin : Function.Injective (asAdd i) := by
    intro x y h
    exact Additive.toMul.injective (hi (congrArg Additive.toMul h))
  obtain ⟨f,hf⟩ := (Module.Baer.of_divisible (Additive Circle)).extension_property_addMonoidHom
    (asAdd i) hin (asAdd χ)
  let ψ : G →* Circle :=
    { toFun := fun x => (f (Additive.ofMul x)).toMul
      map_one' := congrArg Additive.toMul f.map_zero
      map_mul' := fun x y => congrArg Additive.toMul (f.map_add (Additive.ofMul x) (Additive.ofMul y)) }
  exact ⟨ψ,fun x => congrArg Additive.toMul (DFunLike.congr_fun hf (Additive.ofMul x))⟩

end SarnakK.Hecke
