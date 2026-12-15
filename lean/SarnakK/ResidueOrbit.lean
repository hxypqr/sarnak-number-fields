module

public import SarnakK.TorsionAction
public import SarnakK.ResidueUnits
public import SarnakK.OrbitSize
public import SarnakK.ReachableOrbit
public import SarnakK.PolynomialEntries

/-!
# The actual quotient of units labelling a retained component

The finite group is the group of units of the ring of integers
modulo the maximal denominator. Its stabilizer is taken at the
initial torus column. Only vertices reached through retained labels
are required to be killed by that denominator.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ColourMatrix
open SarnakK.OrbitOrders
open scoped Classical NumberField

variable {K V ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    {A : 𝓞 K → Matrix ι ι ℤ} {d b : ℕ}

def labelUnit (b : ℕ) (p : 𝓞 K) : (labelRing K b)ˣ :=
  if h : IsUnit (reduceLabel K b p) then h.unit else 1

theorem labelUnit_spec (p : 𝓞 K) (hp : Prime (Ideal.span {p}))
    (hn : ¬ rationalBelow p ∣ b) :
    (labelUnit b p).val = reduceLabel K b p := by
  have h : IsUnit (reduceLabel K b p) :=
    prime_residue_unit hp ((rationalBelow_spec hp).1.coprime_iff_not_dvd.mpr hn)
  rw [labelUnit, dite_eq_left h]
  exact h.unit_spec

theorem scalar_label (a : (ZMod b)ˣ) :
    (labelUnit b (a.val.val : 𝓞 K)).val = (a.val.val : labelRing K b) := by
  have h : IsUnit (reduceLabel K b (a.val.val : 𝓞 K)) := scalar_residue_unit K a
  rw [labelUnit, dite_eq_left h, h.unit_spec, map_natCast]

omit [NumberField K] [Fintype ι] [DecidableEq ι] in
theorem torsion_columns (E : V → V → 𝓞 K → 𝓞 K → Prop)
    (o : V) (u : V → ι → ℝ)
    (hcomp : ∀ x, Relation.ReflTransGen (avoidsOrder E b) o x →
      ∀ m : ℕ, IntegralOver (m : ℤ) (u x) ↔ b ∣ m) :
    ∃ v : V → ↥(torsion ι b), addOrderOf (v o) = b ∧
      ∀ x, Relation.ReflTransGen (avoidsOrder E b) o x → (v x).val = residue (u x) := by
  have h (x : V) : ∃ z : ↥(torsion ι b),
      Relation.ReflTransGen (avoidsOrder E b) o x → z.val = residue (u x) := by
    by_cases hx : Relation.ReflTransGen (avoidsOrder E b) o x
    · have hi := (hcomp x hx b).mpr (dvd_refl _)
      rw [denominator_minimal, addOrderOf_dvd_iff_nsmul_eq_zero] at hi
      exact ⟨⟨residue (u x),hi⟩,fun _ => rfl⟩
    · exact ⟨0,fun hy => (hx hy).elim⟩
  choose v hv using h
  refine ⟨v,?_,hv⟩
  have he (m : ℕ) : addOrderOf (v o) ∣ m ↔ b ∣ m := by
    rw [← hcomp o .refl m, denominator_minimal, ← hv o .refl,
      addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_dvd_iff_nsmul_eq_zero]
    exact ⟨fun hh => congrArg Subtype.val hh, fun hh => Subtype.ext hh⟩
  exact Nat.dvd_antisymm ((he b).mpr (dvd_refl _)) ((he _).mp (dvd_refl _))

theorem residue_orbit (hA : ColourMatrix A d) (hd : 0 < d) (hb : 0 < b)
    (hpoly : PolynomialEntries A)
    (E : V → V → 𝓞 K → 𝓞 K → Prop) (o : V) (u : V → ι → ℝ)
    (hpq : ∀ x y p q, E x y p q → Prime (Ideal.span {p}) ∧ Prime (Ideal.span {q}))
    (hedge : ∀ x y p q, E x y p q → ∃ z, applyReal (A q) (u x) - applyReal (A p) (u y) =
      column z)
    (hcomp : ∀ x, Relation.ReflTransGen (avoidsOrder E b) o x →
      ∀ m : ℕ, IntegralOver (m : ℤ) (u x) ↔ b ∣ m) :
    ∃ H : Subgroup (labelRing K b)ˣ, b ≤ loss d * Nat.card ((labelRing K b)ˣ ⧸ H) ^ 2 ∧
      ∃ ξ : V → (labelRing K b)ˣ ⧸ H, ∀ x y p q,
        Relation.ReflTransGen (avoidsOrder E b) o x → E x y p q →
        (¬ rationalBelow p ∣ b) → (¬ rationalBelow q ∣ b) →
        QuotientGroup.mk' H (labelUnit b q) * ξ x = QuotientGroup.mk' H (labelUnit b p) * ξ y := by
  let : Finite (labelRing K b)ˣ := residue_units_finite K hb
  have hc : EntryCongruent A b := polynomial_entries_congruent hpoly b
  let instAct := torsionAction b hA hc
  obtain ⟨v,hv,hval⟩ := torsion_columns E o u hcomp
  let f := fun a : (ZMod b)ˣ => labelUnit b (a.val.val : 𝓞 K)
  have hf (a : (ZMod b)ˣ) : f a • v o = (a.val.val ^ d) • v o :=
    torsionAction_nat b hA hc (f a) a.val.val (scalar_label a) (v o)
  refine ⟨MulAction.stabilizer (labelRing K b)ˣ (v o),orbit_size_bound _ hb hv hd f hf,?_⟩
  let F (x y : V) (p q : 𝓞 K) := E x y p q ∧ (¬ rationalBelow p ∣ b) ∧ (¬ rationalBelow q ∣ b)
  have he : ∀ x y p q, Relation.ReflTransGen (joins F) o x → F x y p q →
      labelUnit b q • v x = labelUnit b p • v y := by
    rintro x y p q hx ⟨hxy,hp,hq⟩
    have hy := hx.tail (show joins F x y from ⟨p,q,hxy,hp,hq⟩)
    obtain ⟨h₁,h₂⟩ := hpq x y p q hxy
    obtain ⟨z,hz⟩ := hedge x y p q hxy
    apply Subtype.ext
    rw [torsionAction_apply b hA hc _ q (labelUnit_spec q h₂ hq),
      torsionAction_apply b hA hc _ p (labelUnit_spec p h₁ hp), hval x hx, hval y hy]
    exact torusAction_edge _ _ _ _ z hz
  obtain ⟨ξ,hξ⟩ := reachable_orbit F o (labelUnit b) v he
  exact ⟨ξ,fun x y p q hx hxy hp hq => hξ x y p q hx ⟨hxy,hp,hq⟩⟩

end SarnakK.ColourMatrix
