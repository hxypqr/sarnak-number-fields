module

public import SarnakK.AngularFourier
public import SarnakK.RayCharacter
public import SarnakK.ClassPrimeEstimate

/-!
# The angular family for the untwisted sum

At modulus one every residue is a unit. Choose the trivial Hecke
character itself at the constant mode. On every other mode the angular
function is nontrivial already on the norm-one group, which rules out
a principal term for every class twist.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem one_residue_unit (x : 𝓞 K) : IsUnit (reduceLabel K 1 x) := by
  have he : reduceLabel K 1 x = reduceLabel K 1 1 := by
    apply Ideal.Quotient.eq.mpr
    rw [Nat.cast_one,Ideal.span_singleton_one]
    exact Submodule.mem_top
  rw [he,map_one]
  exact isUnit_one

omit [NumberField K] in
theorem one_residue (x : 𝓞 K) :
    (1 : MulChar (labelRing K 1) ℂ) (reduceLabel K 1 x) = 1 :=
  MulChar.one_apply (one_residue_unit x)

theorem one_compatible (e : (𝓞 K)ˣ) :
    (1 : MulChar (labelRing K 1) ℂ) (reduceLabel K 1 e.val) *
      ((1 : ↥(normOne K) →ₜ* Circle) (normUnits K e) : ℂ) = 1 := by
  rw [one_residue,one_mul]; rfl

theorem angularFamily_one (x : mixedEmbedding.mixedSpace K) :
    angularFamily (1 : ↥(normOne K) →ₜ* Circle) 1 x = 1 := by
  change ((1 * 1 : Circle) : ℂ) = 1
  rw [one_mul,Circle.coe_one]

theorem angularFamily_trivial (i : AngMode K)
    (h : ∀ x, mixedEmbedding.norm x ≠ 0 → angularFamily 1 i x = 1) : i = 1 := by
  apply DFunLike.ext
  intro x
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (normUnits K).range x
  have hn : mixedEmbedding.norm u.val.val = 1 := u.property
  have he := h u.val.val (ne_of_eq_of_ne hn one_ne_zero)
  rw [angularFamily,angularLift,direction_normOne] at he
  change ((1 * i (QuotientGroup.mk' (normUnits K).range u) : Circle) : ℂ) = 1 at he
  rw [one_mul,hu] at he
  exact Circle.coe_eq_one.mp he

theorem principal_mode (i : AngMode K) :
    ∃ χ : HeckeCharacter K, ∃ P : PrincipalData χ 1,
      P.residue = 1 ∧ P.angular = angularFamily 1 i ∧ MatchesRay 1 (angularFamily 1 i) χ ∧
      (i = 1 → χ = 1) := by
  by_cases hi : i = 1
  · subst i
    refine ⟨1,oneData K,rfl,?_,?_,fun _ => rfl⟩
    · exact funext fun x => (angularFamily_one x).symm
    · intro u _
      rw [angularFamily_one,inv_one]; rfl
  · have hhom (t : ℝ) (ht : 0 < t) (p : 𝓞 K) (_ : p ≠ 0) :
        angularFamily 1 i (t • arch K p) = angularFamily 1 i (arch K p) := by
      simp only [angularFamily,angularLift,direction_smul ht]
    obtain ⟨χ,P,hr,ha,hm,_⟩ := realize_principal_data Nat.zero_lt_one
      (1 : MulChar (labelRing K 1) ℂ) (angularFamily 1 i)
      (angularLift_angular (unitModeChar 1 i)) hhom
      (angularFamily_compatible (one_compatible (K := K)) i)
    exact ⟨χ,P,hr,ha,hm,fun he => (hi he).elim⟩

theorem principal_modes (K : Type) [Field K] [NumberField K] :
    ∃ χ : AngMode K → HeckeCharacter K, ∃ P : ∀ i, PrincipalData (χ i) 1,
      (∀ i, (P i).residue = 1) ∧
      (∀ i, (P i).angular = angularFamily 1 i) ∧
      (∀ i, MatchesRay 1 (angularFamily 1 i) (χ i)) ∧
      χ 1 = 1 ∧ ∀ i, i ≠ 1 →
        ¬ ((P i).residue = 1 ∧ ∀ x, mixedEmbedding.norm x ≠ 0 → (P i).angular x = 1) := by
  choose χ P h using (principal_mode (K := K))
  refine ⟨χ,P,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2.1,
    (h 1).2.2.2 rfl,?_⟩
  intro i hi ht
  apply hi
  apply angularFamily_trivial
  rw [← (h i).2.1]
  exact ht.2

end SarnakK.Hecke
